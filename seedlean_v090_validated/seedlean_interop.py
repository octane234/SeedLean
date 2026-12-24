#!/usr/bin/env python3
"""SeedLean 0.6 restricted Lean bridge. No general Lean import; never trusts receipts."""
import argparse, hashlib, json, re, shutil, subprocess, tempfile, sys, zlib
from pathlib import Path
import seedlean as s
import seedlean_dag as dag

VERSION='0.6.0'
FORMAT='3.1.0'
MAX_BYTES=8*1024*1024
MAX_NODES=50000
MAX_EXPANDED=200000
MAX_DEPTH=80
MAX_LEVEL=32
MAX_DECLS=2048
MAX_TOTAL_STEPS=10_000_000
PREFIX='SeedLean06.d_'
class Abstain(s.Reject): pass

def need(ok,msg):
    if not ok: raise s.Reject(msg)
def cap(ok,msg):
    if not ok: raise Abstain(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def canonical(x): return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode('ascii')
def fields(obj,keys):
    need(type(obj) is dict and set(obj)==set(keys.split()),'unexpected object fields')
    return obj

def integer(v):
    need(type(v) is int and 0<=v<=2**31-1,'invalid integer'); return v

def unique_pairs(pairs):
    result={}
    for k,v in pairs:
        need(k not in result,'duplicate JSON key'); result[k]=v
    return result

def read_bound(path):
    with open(path,'rb') as f: b=f.read(MAX_BYTES+1)
    cap(len(b)<=MAX_BYTES,'input bytes'); return b

def foreign_name(n): return PREFIX+n.encode('ascii').hex()
def local_name(n):
    if n.startswith(PREFIX):
        h=n[len(PREFIX):]
        need(bool(re.fullmatch(r'(?:[0-9a-f]{2})+',h)), 'bad bridge name')
        try: x=bytes.fromhex(h).decode('ascii')
        except UnicodeError: raise s.Reject('bad bridge name')
        need(s.valid_name(x) and not s.reserved_primitive(x),'reserved bridge name')
        return x
    need(s.valid_name(n) and not s.reserved_primitive(n),'unsupported declaration name')
    return n

def native_const(n):
    if s.primitive(n):
        if n.startswith('Nat.rec.'):
            u=int(n.rsplit('.',1)[1]); cap(u<=MAX_LEVEL,'universe limit'); return 'Nat.rec',[u]
        return n,[]
    return foreign_name(n),[]

def bridge_const(n,us,known,allow_nat):
    if n in ('Nat','Nat.zero','Nat.succ','Nat.rec'):
        need(allow_nat,'Nat profile requires explicit opt-in')
        if n=='Nat.rec':
            need(len(us)==1,'Nat.rec needs exactly one closed level'); return s.const('Nat.rec.'+str(us[0]))
        need(not us,'Nat primitive universe mismatch'); return s.const(n)
    need(not us,'polymorphic constant unsupported')
    need(n in known,'unknown or forward constant: '+n)
    return s.const(known[n])

class Writer:
    def __init__(self):
        self.rows=[{'meta':{'exporter':{'name':'SeedLean restricted adapter (synthetic)','version':VERSION},'lean':{'githash':'UNVERIFIED','version':'UNVERIFIED'},'format':{'version':FORMAT}}}]
        self.names={'':0}; self.levels={0:0}; self.exprs={}
    def name(self,n):
        if n not in self.names:
            pre,_,last=n.rpartition('.'); p=self.name(pre); i=len(self.names); self.names[n]=i
            self.rows.append({'in':i,'str':{'pre':p,'str':last}})
        return self.names[n]
    def level(self,u):
        cap(u<=MAX_LEVEL,'universe limit')
        if u not in self.levels:
            p=self.level(u-1); i=len(self.levels); self.levels[u]=i; self.rows.append({'il':i,'succ':p})
        return self.levels[u]
    def expr(self,t):
        if t in self.exprs: return self.exprs[t]
        k=t[0]
        if k=='s': row={'sort':self.level(t[1])}
        elif k=='v': row={'bvar':t[1]}
        elif k=='c':
            n,us=native_const(t[1]); row={'const':{'name':self.name(n),'us':[self.level(u) for u in us]}}
        elif k=='a': row={'app':{'fn':self.expr(t[1]),'arg':self.expr(t[2])}}
        elif k in ('l','p'):
            row={'lam' if k=='l' else 'forallE':{'name':self.name('x'),'type':self.expr(t[1]),'body':self.expr(t[2]),'binderInfo':'default'}}
        else: raise s.Reject('unsupported term')
        i=len(self.exprs); self.exprs[t]=i; self.rows.append(dict(row,ie=i)); return i
    def emit(self,k):
        for n,d in k.env.items():
            ni=self.name(foreign_name(n)); ti=self.expr(d.typ); vi=self.expr(d.value)
            v={'name':ni,'levelParams':[],'type':ti,'value':vi,'all':[ni]}
            if d.kind=='def': v.update(hints={'regular':1},safety='safe')
            self.rows.append({'def' if d.kind=='def' else 'thm':v})
        out=b'\n'.join(map(canonical,self.rows))+b'\n'; cap(len(out)<=MAX_BYTES,'output bytes'); return out

class Reader:
    def __init__(self,allow_nat=False,steps=500000):
        self.allow_nat=allow_nat; self.kernel=s.Kernel(steps); self.names={0:''}; self.levels={0:0}; self.exprs={}; self.sizes={}; self.depths={}; self.known={}; self.expanded=0
    def lookup(self,table,i):
        integer(i); need(i in table,'unknown or forward table index'); return table[i]
    def put(self,table,i,v):
        integer(i); need(i not in table,'duplicate table index'); cap(len(table)<MAX_NODES,'table count'); table[i]=v
    def row(self,r):
        need(type(r) is dict,'expected JSON object')
        if 'in' in r:
            fields(r,'in str'); a=fields(r['str'],'pre str'); pre=self.lookup(self.names,a['pre']); n=a['str']
            need(type(n) is str and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_-]{0,255}',n),'unsupported name component')
            name=(pre+'.' if pre else '')+n; cap(len(name)<=1024,'name length'); self.put(self.names,r['in'],name)
        elif 'il' in r:
            # Only numeral successor levels; no max/imax/param syntax in this fragment.
            fields(r,'il succ'); u=self.lookup(self.levels,r['succ'])+1; cap(u<=MAX_LEVEL,'universe limit'); self.put(self.levels,r['il'],u)
        elif 'ie' in r:
            need(len(r)==2,'invalid expression record'); i=integer(r['ie']); tag=next(k for k in r if k!='ie'); v=r[tag]; children=[]
            if tag=='bvar': t=s.var(integer(v)); cap(v<MAX_DEPTH,'binder index limit')
            elif tag=='sort': t=s.sort(self.lookup(self.levels,v))
            elif tag=='const':
                fields(v,'name us'); n=self.lookup(self.names,v['name']); need(type(v['us']) is list,'universe list'); us=[self.lookup(self.levels,u) for u in v['us']]; t=bridge_const(n,us,self.known,self.allow_nat)
            elif tag=='app':
                fields(v,'fn arg'); children=[v['fn'],v['arg']]; t=s.app(*(self.lookup(self.exprs,c) for c in children))
            elif tag in ('lam','forallE'):
                fields(v,'name type body binderInfo'); self.lookup(self.names,v['name']); need(v['binderInfo']=='default','non-explicit binder unsupported'); children=[v['type'],v['body']]; t=('l' if tag=='lam' else 'p',*(self.lookup(self.exprs,c) for c in children))
            else: raise s.Reject('unsupported expression: '+tag)
            size=1+sum(self.sizes[c] for c in children); depth=1+max([self.depths[c] for c in children] or [0]); cap(size<=MAX_EXPANDED and depth<=MAX_DEPTH,'expression expansion/depth'); self.put(self.exprs,i,t); self.sizes[i]=size; self.depths[i]=depth
        elif set(r) in ({'def'},{'thm'}):
            tag=next(iter(r)); v=fields(r[tag],'name levelParams type value all'+(' hints safety' if tag=='def' else ''))
            need(v['levelParams']==[],'universe parameters unsupported'); ni=integer(v['name']); need(type(v['all']) is list and len(v['all'])==1 and type(v['all'][0]) is int and v['all'][0]==ni,'mutual declarations unsupported')
            if tag=='def':
                need(v['safety']=='safe','unsafe or partial definition'); h=v['hints']; need(h=='abbrev' or (type(h) is dict and set(h)=={'regular'}),'opaque definition unsupported');
                if type(h) is dict: integer(h['regular'])
            n=self.lookup(self.names,ni); name=local_name(n); need(n not in self.known,'duplicate foreign declaration'); cap(len(self.known)<MAX_DECLS,'declaration count')
            typ=self.lookup(self.exprs,v['type']); val=self.lookup(self.exprs,v['value']); self.expanded+=self.sizes[v['type']]+self.sizes[v['value']]; cap(self.expanded<=MAX_EXPANDED,'aggregate expansion')
            self.kernel.add(name,s.Decl('def' if tag=='def' else 'theorem',typ,val)); cap(self.kernel.total_steps<=MAX_TOTAL_STEPS,'total kernel work'); self.known[n]=name
        else: raise s.Reject('unsupported record: '+str(list(r)))
    def parse(self,b):
        cap(len(b)<=MAX_BYTES,'input bytes'); lines=b.splitlines(); need(bool(lines),'missing metadata'); cap(len(lines)<=MAX_NODES*3+MAX_DECLS,'record count')
        def parse(line):
            cap(len(line)<=65536,'record bytes'); return json.loads(line,object_pairs_hook=unique_pairs,parse_constant=lambda x: (_ for _ in ()).throw(s.Reject('nonfinite JSON')))
        meta=fields(parse(lines[0]),'meta')['meta']; fields(meta,'exporter lean format'); fields(meta['format'],'version'); need(meta['format']['version']==FORMAT,'unsupported format version'); fields(meta['exporter'],'name version'); fields(meta['lean'],'githash version'); need(all(type(x) is str for a in meta.values() for x in a.values()),'metadata must be strings')
        for line in lines[1:]: self.row(parse(line))
        need(bool(self.kernel.env),'empty declaration set'); return self.kernel

def validate_fragment(k):
    cap(len(k.env)<=MAX_DECLS,'declaration count'); total=0
    for n,d in k.env.items():
        cap(len(n)<=100,'declaration name length')
        for t in (d.typ,d.value):
            todo=[(t,1)]
            while todo:
                q,depth=todo.pop(); total+=1; cap(total<=MAX_EXPANDED and depth<=MAX_DEPTH,'expanded term limit')
                if q[0]=='s': cap(q[1]<=MAX_LEVEL,'universe limit')
                if q[0]=='c' and s.primitive(q[1]): native_const(q[1])
                if q[0] in 'pla': todo.extend(((q[1],depth+1),(q[2],depth+1)))

def lean_term(t,ctx=()):
    k=t[0]
    if k=='s': return '(Sort '+str(t[1])+')'
    if k=='v': return ctx[t[1]]
    if k=='c':
        n,us=native_const(t[1]); return '(@'+n+('.{'+str(us[0])+'}' if us else '')+')'
    if k=='a': return '('+lean_term(t[1],ctx)+' '+lean_term(t[2],ctx)+')'
    name='slv'+str(len(ctx)); typ=lean_term(t[1],ctx); body=lean_term(t[2],(name,)+ctx)
    return '('+('fun' if k=='l' else '∀')+' ('+name+' : '+typ+') '+('=>' if k=='l' else ',')+' '+body+')'

def raw_expr(t):
    k=t[0]
    def level(u): return '(Lean.Level.succ '*u+'Lean.Level.zero'+')'*u
    if k=='s': return '(Lean.Expr.sort '+level(t[1])+')'
    if k=='v': return '(Lean.Expr.bvar '+str(t[1])+')'
    if k=='c':
        n,us=native_const(t[1]); return '(Lean.Expr.const `'+n+' ['+', '.join(map(level,us))+'])'
    if k=='a': return '(Lean.Expr.app '+raw_expr(t[1])+' '+raw_expr(t[2])+')'
    return '(Lean.Expr.'+('lam' if k=='l' else 'forallE')+' `x '+raw_expr(t[1])+' '+raw_expr(t[2])+' Lean.BinderInfo.default)'

LEAN_HEADER='''import Lean
open Lean Elab Command
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

-- Compare core expressions; binder names and source metadata are nonsemantic.
-- Binder annotations, universe levels, constant names and proof bodies are checked.
private def slSame : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | Nat.succ f, .mdata _ a, b => slSame f a b
  | Nat.succ f, a, .mdata _ b => slSame f a b
  | Nat.succ _, .bvar a, .bvar b => a == b
  | Nat.succ _, .sort a, .sort b => a == b
  | Nat.succ _, .const a u, .const b v => a == b && u == v
  | Nat.succ f, .app a b, .app c d => slSame f a c && slSame f b d
  | Nat.succ f, .lam _ a b i, .lam _ c d j => i == j && slSame f a c && slSame f b d
  | Nat.succ f, .forallE _ a b i, .forallE _ c d j => i == j && slSame f a c && slSame f b d
  | _, _, _ => false

private def slAudit (n : Name) (isThm : Bool) (t v : Expr) : CommandElabM Unit := do
  let some ci := (← getEnv).find? n | throwError "missing bridge declaration"
  if !ci.levelParams.isEmpty || !slSame 512 ci.type t then
    throwError "bridge statement mismatch"
  match ci with
  | .thmInfo x =>
    if !isThm || !slSame 512 x.value v then throwError "bridge theorem body mismatch"
  | .defnInfo x =>
    if isThm || !slSame 512 x.value v then throwError "bridge definition body mismatch"
  | _ => throwError "bridge declaration kind mismatch"

'''

def lean_source(k):
    lines=[LEAN_HEADER]
    for n,d in k.env.items():
        fn=foreign_name(n); isthm=d.kind=='theorem'; kind='theorem' if isthm else 'noncomputable def'
        lines.append(f'{kind} {fn} : {lean_term(d.typ)} :=\n  {lean_term(d.value)}\n')
        lines.append(f'run_cmd slAudit `{fn} {str(isthm).lower()} {raw_expr(d.typ)} {raw_expr(d.value)}\n')
    lines.append('run_cmd logInfo "SEEDLEAN06_EXACT_AUDIT_COMPLETE"\n')
    b='\n'.join(lines).encode('utf-8'); cap(len(b)<=MAX_BYTES,'Lean source bytes'); return b

def fingerprints(k): return {n:s.statement_digest(k,n) for n,d in k.env.items() if d.kind=='theorem'}

def admit_bounded(entries):
    from types import SimpleNamespace
    validate_fragment(SimpleNamespace(env=dict(entries)))
    k=s.Kernel()
    for n,d in entries:
        k.add(n,d); cap(k.total_steps<=MAX_TOTAL_STEPS,'total kernel work')
    return k

def prepare(b):
    k=admit_bounded(dag.decode(b)[0])
    nd=Writer().emit(k); imported=Reader(allow_nat=True).parse(nd)
    need(imported.env==k.env and dag.encode(imported.env)==b,'exact roundtrip mismatch')
    need(fingerprints(imported)==fingerprints(k),'statement fingerprint mismatch')
    src=lean_source(k)
    receipt={'version':VERSION,'format':FORMAT,'scope':'explicit closed fragment; fixed Nat profile; no native Church-to-inductive equivalence', 'dag_sha256':sha(b),'ndjson_sha256':sha(nd),'lean_source_sha256':sha(src),'declarations':len(k.env),'theorems':len(fingerprints(k)),'fingerprints':fingerprints(k),'translation_contract':{'direction':'SeedLean -> restricted Expr -> SeedLean','forward':'exact explicit term mapping','backward':'exact declaration roundtrip, including bodies and statement fingerprints','name_mapping':'SeedLean06.d_ + ASCII hex; injective','binder_policy':'explicit only; binder names ignored','nat_profile':s.NAT_PROFILE,'native_lean_obligation':'execute generated source and compare actual kernel declaration types and bodies'},'native_kernel':'UNVERIFIED','external_meaning':'UNVERIFIED','kernel_sha256':sha(Path(s.__file__).read_bytes()),'bridge_sha256':sha(Path(__file__).read_bytes())}
    packed=b'SLT06'+zlib.compress(canonical(receipt),9)
    return k,nd,src,packed

def receipt_payload(data):
    need(data.startswith(b'SLT06'),'receipt header')
    cap(len(data)<=MAX_BYTES,'receipt bytes')
    dec=zlib.decompressobj(); out=dec.decompress(data[5:],MAX_BYTES+1)
    cap(len(out)<=MAX_BYTES and not dec.unconsumed_tail,'receipt expansion')
    need(dec.eof and not dec.unused_data,'truncated or trailing receipt data')
    return out

def run_lean(src,exe='lean',timeout=120):
    path=shutil.which(exe)
    if not path: raise Abstain('Lean executable unavailable; native verification UNVERIFIED')
    path=str(Path(path).resolve()) if Path(path).name.lower() not in ('lean','lean.exe') else str(Path(path).absolute())
    try:
        # Keep caller cwd so elan selects the pinned local toolchain. Temporary file only.
        ver=subprocess.run([path,'--version'],capture_output=True,timeout=timeout,check=False)
        need(ver.returncode==0,'Lean version command failed')
        with tempfile.TemporaryDirectory(prefix='seedlean06_') as td:
            p=Path(td)/'Bridge.lean'; p.write_bytes(src)
            r=subprocess.run([path,str(p)],capture_output=True,timeout=timeout,check=False)
        out=(r.stdout+r.stderr).decode('utf-8','replace')
        need(r.returncode==0 and 'SEEDLEAN06_EXACT_AUDIT_COMPLETE' in out,'Lean did not complete exact audit:\n'+out[-10000:])
        return {'native_kernel':'ACCEPT','lean_version':ver.stdout.decode('utf-8','replace').strip(),'lean_source_sha256':sha(src),'stdout_sha256':sha(r.stdout),'stderr_sha256':sha(r.stderr),'external_meaning':'UNVERIFIED'}
    except subprocess.TimeoutExpired: raise Abstain('Lean process timeout')

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION); sub=p.add_subparsers(dest='cmd',required=True)
    e=sub.add_parser('export'); e.add_argument('dag'); e.add_argument('-o','--output',required=True)
    i=sub.add_parser('import'); i.add_argument('ndjson'); i.add_argument('-o','--output',required=True); i.add_argument('--assume-nat-profile',action='store_true')
    v=sub.add_parser('verify'); v.add_argument('dag'); v.add_argument('bundle'); v.add_argument('--oracle',action='store_true'); v.add_argument('--lean',action='store_true'); v.add_argument('--lean-exe',default='lean'); v.add_argument('--timeout',type=int,default=120)
    a=p.parse_args(argv)
    try:
        if a.cmd=='import':
            k=Reader(a.assume_nat_profile).parse(read_bound(a.ndjson)); b=dag.encode(k.env); dag.admit(dag.decode(b)[0]); dag.atomic_write(a.output,b); print(f'ACCEPT SeedLean: {len(k.env)} declarations; native Lean UNVERIFIED'); return 0
        k,nd,src,receipt=prepare(read_bound(a.dag)); files={'bridge.ndjson':nd,'Bridge.lean':src,'receipt.slt':receipt}
        if a.cmd=='export':
            out=Path(a.output); out.mkdir(exist_ok=False); 
            try:
                for n,b in files.items(): (out/n).write_bytes(b)
            except BaseException:
                shutil.rmtree(out); raise
            print(f'ACCEPT SeedLean: {len(k.env)} declarations; {len(fingerprints(k))} theorems; native Lean UNVERIFIED'); return 0
        for n,b in files.items():
            actual=read_bound(Path(a.bundle)/n)
            if n=='receipt.slt': need(receipt_payload(actual)==receipt_payload(b),'bundle mismatch: '+n)
            else: need(actual==b,'bundle mismatch: '+n)
        if a.oracle:
            from reference_interop import Oracle
            print('Independent Python NbE oracle ACCEPT:',Oracle().check_entries(list(k.env.items())),'oracle units')
        if a.lean: print(json.dumps(run_lean(src,a.lean_exe,a.timeout),sort_keys=True))
        else: print('ACCEPT exact structural roundtrip; native Lean UNVERIFIED')
        return 0
    except (Abstain,RecursionError,MemoryError) as e: print('ABSTAIN:',e); return 2
    except (s.Reject,ValueError,TypeError,KeyError,IndexError,OSError,zlib.error) as e:
        if 'budget exhausted' in str(e): print('ABSTAIN:',e); return 2
        print('REJECT:',e); return 1
if __name__=='__main__': sys.exit(main())
