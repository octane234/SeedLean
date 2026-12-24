#!/usr/bin/env python3
"""SeedLean 0.6.1: synchronous, dependency-scoped Lean audit. Never trusts a receipt."""
import argparse, json, re, shutil, subprocess, sys, tempfile, zlib, time
from pathlib import Path
import seedlean as s
import seedlean_dag as d
import seedlean_interop as b
VERSION='0.6.1'
HERE=Path(__file__).resolve().parent
HEADER=(HERE/'direct_header.lean.txt').read_bytes().decode('utf8')
CONTROL=(HERE/'direct_control.lean.txt').read_bytes().decode('utf8')
RAW_MARKER='SEEDLEAN06_RAW_ARITHMETIC_AUDIT_COMPLETE'
SHARED_MARKER='SEEDLEAN061_DIRECT_AUDIT_COMPLETE'
MAX_BYTES=b.MAX_BYTES
MAX_LOG=4*1024*1024
CHUNK=64
MAGIC=b'SLT061\0'
need=b.need; cap=b.cap; Abstain=b.Abstain; sha=b.sha; canonical=b.canonical

# Exactly the synchronous harness confirmed on Windows in v0.6 RawArithmeticAudit_v2.
# Additional shared-expression helper uses checked indexing, not get! defaults.
HELPERS='''private inductive SLNode where
  | s (u : Nat)
  | v (i : Nat)
  | c (n : Name) (us : List Nat)
  | a (f x : Nat)
  | l (t v : Nat)
  | p (t v : Nat)

private def slLevel : Nat → Level
  | 0 => .zero
  | Nat.succ u => .succ (slLevel u)

private def slGet (es : Array Expr) (i : Nat) : CommandElabM Expr := do
  match es[i]? with
  | some e => pure e
  | none => throwError "invalid shared expression index"

private def slBuild (input : Array Expr) (rows : Array SLNode) : CommandElabM (Array Expr) := do
  let mut es := input
  for row in rows do
    let e : Expr ← match row with
      | .s u => pure (Expr.sort (slLevel u))
      | .v i => pure (Expr.bvar i)
      | .c n us => pure (Expr.const n (us.map slLevel))
      | .a i j => do
        let f ← slGet es i
        let x ← slGet es j
        pure (Expr.app f x)
      | .l i j => do
        let t ← slGet es i
        let v ← slGet es j
        pure (Expr.lam `x t v .default)
      | .p i j => do
        let t ← slGet es i
        let v ← slGet es j
        pure (Expr.forallE `x t v .default)
    es := es.push e
  pure es

private def slAdmitRows (input : Kernel.Environment) (es : Array Expr)
    (rows : Array (Name × Bool × Nat × Nat)) : CommandElabM Kernel.Environment := do
  let mut env := input
  for (n, isThm, i, j) in rows do
    let t ← slGet es i
    let v ← slGet es j
    env ← slAdmit env n isThm t v
  pure env

'''

def bounded_source(lines, limit=MAX_BYTES):
    cap(type(limit) is int and 0<limit<=MAX_BYTES,'source byte contract')
    out=bytearray()
    for line in lines:
        v=line.encode('utf8'); cap(len(out)+len(v)<=limit,'native source byte budget'); out.extend(v)
    return bytes(out)

def load_parent(raw):
    cap(len(raw)<=MAX_BYTES,'input bytes')
    entries,stats=d.decode(raw)
    cap(stats['unique_nodes']<=b.MAX_NODES,'dictionary node limit')
    k=b.admit_bounded(entries)
    need(d.encode(k.env)==raw,'noncanonical parent')
    return k

def select(k,targets=()):
    targets=tuple(targets)
    need(len(set(targets))==len(targets),'duplicate requested target')
    need(all(n in k.env for n in targets),'unknown requested target')
    ordered=[n for n in k.env if n in targets] if targets else list(k.env)
    names=s.closure(k,ordered)
    raw=d.encode({n:k.env[n] for n in names})
    q=b.admit_bounded(d.decode(raw)[0]); need(q.env=={n:k.env[n] for n in names},'selected environment mismatch')
    fps=b.fingerprints(q)
    need(all(s.statement_digest(k,n)==v for n,v in fps.items()),'selected fingerprint mismatch')
    return raw,q,ordered

def dictionary(k):
    pool=d.Pool(); roots=[]
    for n,decl in k.env.items():
        roots.append((n,decl.kind=='theorem',pool.term(decl.typ),pool.term(decl.value)))
        cap(len(pool.records)<=b.MAX_NODES,'dictionary node limit')
    return pool.records,roots

def node_line(row):
    tag=row[0]
    if tag=='c':
        n,us=b.native_const(row[1]); return f'.c `{n} ['+', '.join(map(str,us))+']'
    if tag in ('s','v'): return f'.{tag} {row[1]}'
    need(tag in ('a','p','l'),'unsupported shared node'); return f'.{tag} {row[1]} {row[2]}'

def marker(layout,selected):
    return RAW_MARKER if layout=='raw' else SHARED_MARKER+' '+sha(selected)

def raw_source(k,limit=MAX_BYTES):
    def lines():
        yield HEADER; yield CONTROL
        for n,x in k.env.items():
            yield f'  -- {n}\n  kenv ← slAdmit kenv `{b.foreign_name(n)} {str(x.kind=="theorem").lower()} {b.raw_expr(x.typ)} {b.raw_expr(x.value)}\n'
        yield f'  logInfo "{RAW_MARKER}"\n'
    return bounded_source(lines(),limit)

def shared_source(k,selected,limit=MAX_BYTES):
    records,roots=dictionary(k)
    def lines():
        yield HEADER; yield HELPERS
        for start in range(0,len(records),CHUNK):
            yield f'private def slNodes{start//CHUNK} : Array SLNode := #[\n'
            yield ',\n'.join('  '+node_line(r) for r in records[start:start+CHUNK])+'\n]\n\n'
        for start in range(0,len(roots),CHUNK):
            yield f'private def slDecls{start//CHUNK} : Array (Name × Bool × Nat × Nat) := #[\n'
            yield ',\n'.join(f'  (`{b.foreign_name(n)}, {str(th).lower()}, {t}, {v})' for n,th,t,v in roots[start:start+CHUNK])+'\n]\n\n'
        yield CONTROL
        yield '  let mut es : Array Expr := #[]\n'
        for i in range((len(records)+CHUNK-1)//CHUNK): yield f'  es ← slBuild es slNodes{i}\n'
        yield f'  if es.size != {len(records)} then throwError "shared dictionary size mismatch"\n'
        for i in range((len(roots)+CHUNK-1)//CHUNK): yield f'  kenv ← slAdmitRows kenv es slDecls{i}\n'
        yield f'  logInfo "{marker("shared",selected)}"\n'
    return bounded_source(lines(),limit)

def expected_log(k,layout,selected):
    return ['RAW NEGATIVE CONTROL REJECTED: declaration type mismatch',
            'RAW AUDIT OK: SeedLean06.good_control','RAW POSITIVE CONTROL ACCEPTED']+[
            'RAW AUDIT OK: '+b.foreign_name(n) for n in k.env]+[marker(layout,selected)]

def audit_transcript(stdout,stderr,returncode,expected):
    cap(len(stdout)+len(stderr)<=MAX_LOG,'native log size')
    text=(stdout+b'\n'+stderr).decode('utf8','replace')
    if returncode!=0 and re.search(r'maximum (?:recursion depth|number of heartbeats)|deterministic timeout|maximum heartbeat|out of memory',text,re.I):
        raise Abstain('native resource exhaustion; audit incomplete:\n'+text[-12000:])
    need(returncode==0,'Lean nonzero exit:\n'+text[-12000:])
    need(not re.search(r'(?:^|:\s*)(?:error|warning):',text,re.M|re.I),'Lean emitted diagnostics:\n'+text[-12000:])
    observed=[]
    for line in text.splitlines():
        # Lean CLI info lines have file:line:column: info: prefix; plain lines also accepted.
        msg=line.split(': info: ',1)[-1].strip().removeprefix('info: ')
        if msg.startswith(('RAW ','SEEDLEAN06_RAW_','SEEDLEAN061_DIRECT_')): observed.append(msg)
    need(observed==expected,'native audit transcript incomplete, unexpected, duplicated or out of order')
    return len(observed)-4

def receipt_payload(data):
    cap(len(data)<=MAX_BYTES,'receipt input bytes'); need(data.startswith(MAGIC),'receipt header')
    z=zlib.decompressobj(); out=z.decompress(data[len(MAGIC):],MAX_BYTES+1)
    cap(len(out)<=MAX_BYTES and not z.unconsumed_tail,'receipt expansion')
    need(z.eof and not z.unused_data,'receipt truncated or trailing data'); return out

def prepare(raw,targets=(),layout='shared',limit=MAX_BYTES):
    need(layout in ('raw','shared'),'unsupported layout')
    parent=load_parent(raw); selected,k,ordered=select(parent,targets)
    src=raw_source(k,limit) if layout=='raw' else shared_source(k,selected,limit)
    stats=d.decode(selected)[1]
    receipt={'version':VERSION,'layout':layout,'parent_sha256':sha(raw),'selected_sha256':sha(selected),
        'source_sha256':sha(src),'targets':ordered,'admitted_scope':list(k.env),'full_scope':len(parent.env)==len(k.env),
        'fingerprints':b.fingerprints(k),'declarations':len(k.env),'theorems':len(b.fingerprints(k)),
        'logical_work':k.total_steps,'parent_logical_work':parent.total_steps,'prepare_admission_work':parent.total_steps+k.total_steps,'dictionary_nodes':stats['unique_nodes'],'expanded_nodes':stats['expanded_nodes'],
        'contract':{'max_source_bytes':limit,'max_input_bytes':MAX_BYTES,'max_nodes':b.MAX_NODES,'max_declarations':b.MAX_DECLS,
        'max_expanded':b.MAX_EXPANDED,'max_depth':b.MAX_DEPTH,'max_universe':b.MAX_LEVEL,'max_work':b.MAX_TOTAL_STEPS,
        'nat_profile':s.NAT_PROFILE,'native_api':'Kernel.Environment.addDeclCore','native_version':'4.36.0',
        'binder_policy':'exact types and bodies modulo binder names and mdata; explicit binder info',
        'scope_policy':'transitive type and body dependencies; no proof admission via receipt'},
        'implementation':{n:sha((HERE/n).read_bytes()) for n in ['seedlean.py','seedlean_dag.py','seedlean_interop.py','seedlean_direct.py','direct_header.lean.txt','direct_control.lean.txt','reference_direct.py','reference_interop.py','reference_dag.py']},
        'native_kernel':'UNVERIFIED','external_meaning':'UNVERIFIED'}
    packed=MAGIC+zlib.compress(canonical(receipt),9)
    return k,selected,src,packed,receipt

def process(exe,args,timeout,folder):
    # Output is spooled rather than held in unbounded RAM. File size checked before read.
    # Native executable is trusted; timeout is per invocation, not an OS memory/disk cap.
    out=Path(folder)/'stdout.log'; err=Path(folder)/'stderr.log'
    with out.open('wb') as a,err.open('wb') as c:
        try: r=subprocess.run([exe,*args],stdout=a,stderr=c,timeout=timeout,check=False)
        except subprocess.TimeoutExpired: raise Abstain('Lean process timeout; native verification UNVERIFIED')
    cap(out.stat().st_size+err.stat().st_size<=MAX_LOG,'native log size')
    return r.returncode,out.read_bytes(),err.read_bytes()

def run_native(k,selected,src,layout,exe='lean',timeout=420):
    cap(type(timeout) is int and 0<timeout<=3600,'native timeout contract')
    need(layout in ('raw','shared'),'unsupported layout')
    need(d.encode(k.env)==selected,'native scope mismatch')
    expected_src=raw_source(k) if layout=='raw' else shared_source(k,selected)
    need(src==expected_src,'refusing unregenerated native source')
    path=shutil.which(exe)
    if not path: raise Abstain('Lean executable unavailable; native verification UNVERIFIED')
    path=str(Path(path).absolute()); start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='seedlean061_') as td:
        rc,o,e=process(path,['--version'],timeout,td)
        need(rc==0,'Lean version command failed')
        version=o.decode('utf8','replace').strip()
        if not re.search(r'^Lean \(version 4\.36\.0,',version): raise Abstain('native Lean 4.36.0 required; observed '+version)
        p=Path(td)/'DirectAudit.lean'; p.write_bytes(src)
        rc,o,e=process(path,[str(p)],timeout,td)
        count=audit_transcript(o,e,rc,expected_log(k,layout,selected)); need(count==len(k.env),'native declaration count mismatch')
        return {'native_kernel':'ACCEPT','lean_version':version,'layout':layout,'selected_sha256':sha(selected),
            'source_sha256':sha(src),'audited_declarations':count,'stdout_sha256':sha(o),'stderr_sha256':sha(e),
            'stdout_utf8':o.decode('utf8','replace'),'stderr_utf8':e.decode('utf8','replace'),
            'elapsed_s':time.monotonic()-start,'external_meaning':'UNVERIFIED'}

def files_for(selected,src,packed): return {'certificate.sld':selected,'DirectAudit.lean':src,'receipt.slt':packed}

def check_bundle(path,selected,src,packed):
    for n,v in files_for(selected,src,packed).items():
        actual=b.read_bound(Path(path)/n)
        if n=='receipt.slt': need(receipt_payload(actual)==receipt_payload(v),'bundle mismatch: '+n)
        else: need(actual==v,'bundle mismatch: '+n)

def main(argv=None):
    for stream in (sys.stdout,sys.stderr):
        if hasattr(stream,'reconfigure'): stream.reconfigure(encoding='utf-8',errors='backslashreplace')
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION)
    sub=p.add_subparsers(dest='cmd',required=True)
    for name in ('export','verify'):
        q=sub.add_parser(name); q.add_argument('dag'); q.add_argument('--target',action='append',default=[]); q.add_argument('--layout',choices=['raw','shared'],default='shared'); q.add_argument('--max-source-bytes',type=int,default=MAX_BYTES)
        if name=='export': q.add_argument('-o','--output',required=True)
        else:
            q.add_argument('bundle'); q.add_argument('--oracle',action='store_true'); q.add_argument('--lean',action='store_true'); q.add_argument('--lean-exe',default='lean'); q.add_argument('--timeout',type=int,default=420); q.add_argument('--native-receipt')
    a=p.parse_args(argv)
    try:
        if a.cmd=='verify' and a.native_receipt:
            need(a.lean,'native receipt requires --lean')
            need(not Path(a.native_receipt).exists(),'native receipt output already exists; choose fresh path')
        k,selected,src,packed,receipt=prepare(b.read_bound(a.dag),a.target,a.layout,a.max_source_bytes)
        if a.cmd=='export':
            out=Path(a.output); out.mkdir(exist_ok=False)
            try:
                for n,v in files_for(selected,src,packed).items(): (out/n).write_bytes(v)
            except BaseException: shutil.rmtree(out); raise
        else:
            check_bundle(a.bundle,selected,src,packed)
            if a.oracle:
                from reference_interop import Oracle
                receipt['oracle_units']=Oracle().check_entries(list(k.env.items()))
                if a.layout=='shared':
                    from reference_direct import compare
                    try: receipt['reference_dictionary_nodes']=compare(src,selected)
                    except AssertionError as exc: raise s.Reject('independent dictionary correspondence failed') from exc
            if a.lean:
                result=run_native(k,selected,src,a.layout,a.lean_exe,a.timeout)
                result.update(parent_sha256=receipt['parent_sha256'],targets=receipt['targets'],fingerprints=receipt['fingerprints'],admitted_scope=receipt['admitted_scope'],full_scope=receipt['full_scope'],prepared_receipt_sha256=sha(receipt_payload(packed)))
                if a.native_receipt: d.atomic_write(a.native_receipt,canonical(result)+b'\n')
                receipt['native_kernel']='ACCEPT'; receipt['native_result']={k:v for k,v in result.items() if k not in ('stdout_utf8','stderr_utf8','fingerprints','targets','admitted_scope')}
        print(json.dumps(receipt,sort_keys=True,ensure_ascii=True)); return 0
    except (Abstain,RecursionError,MemoryError) as e: print('ABSTAIN:',e); return 2
    except (s.Reject,ValueError,TypeError,KeyError,IndexError,OSError,zlib.error) as e:
        if 'budget exhausted' in str(e): print('ABSTAIN:',e); return 2
        print('REJECT:',e); return 1
if __name__=='__main__': sys.exit(main())
