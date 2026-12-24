#!/usr/bin/env python3
"""SeedLean v0.7: executable structural differential audit and formal Lean runner."""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path
import seedlean as s, seedlean_dag as dag, reference_dag as rd, reference_interop as ref
import seedlean_direct as direct, formal_model as m
HERE=Path(__file__).resolve().parent
VERSION='0.7.0'
THEOREMS=('scoped_reflect','scope_mono','lift_zero','lift_scope','lift_above_scope','subst_scope','beta_scope','recType_scope','piLevel_prop','piLevel_type','iota_zero_scope','iota_succ_scope','admission_has_type','checked_env_scope','preflight_sound','identity_typing','ctxLookup_bound','typing_term_scope','untyped_conversion_counterexample','identity_statement_typing','identity_admissible','subst_above_scope','simpleType_closed','simpleType_sort','simpleLookup_embed','simpleInfer_sound','simpleAdmission_sound')
MARKER='SEEDLEAN07_FORMAL_FIXTURES_COMPLETE'
class Failure(Exception): pass
class Abstain(Exception): pass

def sha(x): return hashlib.sha256(x).hexdigest()
def require(ok,msg):
    if not ok: raise Failure(msg)
def frozen_fps():
    return dict(line.split() for line in (HERE/'arithmetic_dag_results.txt').read_text().splitlines() if len(line.split())==2 and len(line.split()[1])==64)

def check_pair(entries):
    k=s.Kernel(); o=ref.Oracle()
    for n,d in entries:
        k.add(n,d); o.add(n,d)
    return k,o

def result_of(check,entry):
    try: check(*entry); return 'ACCEPT'
    except s.Reject: return 'REJECT'
    except (RecursionError,MemoryError): return 'ABSTAIN'
    except (KeyError,IndexError): return 'REJECT_ORACLE_LOOKUP'

def audit(per_seed=128):
    require(1<=per_seed<=2048,'vector count limit')
    entries=rd.read_fixture((HERE/'arithmetic.sld').read_bytes()); k,o=check_pair(entries)
    require(dag.encode(k.env)==(HERE/'arithmetic.sld').read_bytes(),'arithmetic bytes mismatch')
    fps={n:s.statement_digest(k,n) for n,d in entries if d.kind=='theorem'}
    require(fps==frozen_fps(),'fingerprint mismatch')
    # Exact schema agreement between the two Python implementations.
    prim=['Nat','Nat.zero','Nat.succ']+[f'Nat.rec.{i}' for i in range(33)]
    for p in prim:
        a=s.primitive_type(p); b=o.primitive_type(p)
        require(a==b and m.scoped(a,0),'primitive schema mismatch: '+p)
    counter={'seeded_vectors':0,'lift_equal':0,'subst_equal':0,'closed_above_cutoff':0,'zero_lift':0,'scoped_fixture_occurrences':0,'fixture_substitutions':0}
    for seed,j,n,dep,a,c,body,arg in m.vectors(per_seed):
        old=n+dep+1
        x=s.shift(body,a,c,s.Budget()); y=m.named_lift(body,old,a,c)
        require(x==y and m.scoped(x,old+a),f'lift: {seed}/{j}')
        x=s.instantiate(body,arg,s.Budget(),dep); y=m.named_subst(body,arg,n,dep)
        require(x==y and m.scoped(x,n+dep),f'subst: {seed}/{j}')
        require(s.shift(body,0,c)==body,'zero lift'); require(s.shift(body,a,old)==body,'above scope')
        for key in ('seeded_vectors','lift_equal','subst_equal','closed_above_cutoff','zero_lift'): counter[key]+=1
    for name,d in entries:
        for root in (d.typ,d.value):
            for t,depth in m.walk(root):
                require(m.scoped(t,depth),f'fixture scope: {name}')
                require(s.shift(t,1,depth)==t,'fixture above-scope lift')
                require(s.shift(t,1,0)==m.named_lift(t,depth,1,0),'fixture lift')
                counter['scoped_fixture_occurrences']+=1
                if depth:
                    arg=('c','Nat.zero')
                    require(s.instantiate(t,arg,s.Budget())==m.named_subst(t,arg,depth-1,0),'fixture subst')
                    counter['fixture_substitutions']+=1
    # Negative controls are mathematical or structural, not timing measurements.
    N=s.const('Nat'); Z=s.const('Nat.zero'); SU=s.const('Nat.succ'); P=s.sort(0)
    bad=[('bad_scope',s.Decl('def',N,s.var(0))),('bad_type',s.Decl('def',N,P)),
         ('bad_thm',s.Decl('theorem',N,Z)),('bad_app',s.Decl('def',N,s.app(Z,Z))),
         ('bad_universe',s.Decl('def',P,P)),('erased_open',s.Decl('def',N,s.app(s.lam(N,Z),s.var(0))))]
    rejected=[]
    for name,d in bad:
        q=s.Kernel(); r=ref.Oracle(); x=result_of(q.add,(name,d)); y=result_of(r.add,(name,d))
        require(x==y=='REJECT' and not q.env and not r.globals and not r.types,'negative/transaction failure: '+name)
        rejected.append(name)
    # Demonstrate why untyped conversion is not itself a scope certificate.
    erased=s.app(s.lam(N,Z),s.var(0)); q=s.Kernel()
    require(q.equal(erased,Z) and not m.scoped(erased,0),'untyped conversion boundary')
    # Recursor computation at concrete and stuck terms, checked independently.
    recs=0
    for u in (0,1,2,32):
        # For u>0 choose a family Nat -> Sort u returning Sort(u-1) (u=1 returns Prop).
        # The u=0 motive is a proposition family; use a closed encoded identity proposition.
        if u==0:
            prop=s.pi(P,s.pi(s.var(0),s.var(1))); v=s.lam(P,s.lam(s.var(0),s.var(0))); motive=s.lam(N,prop)
            dom=prop
        else:
            dom=s.sort(u-1); v=s.const('Nat') if u==2 else (s.sort(u-2) if u>=2 else s.pi(P,s.pi(s.var(0),s.var(1))))
            if u==2: v=s.const('Nat')
            motive=s.lam(N,dom)
        step=s.lam(N,s.lam(dom,s.var(0)))
        for i in range(5):
            numeral=Z
            for _ in range(i): numeral=s.app(SU,numeral)
            term=s.app(s.app(s.app(s.app(s.const(f'Nat.rec.{u}'),motive),v),step),numeral)
            q=s.Kernel(); r=ref.Oracle(); d=s.Decl('def',dom,term)
            q.add('rec_probe',d); r.add('rec_probe',d)
            require(q.equal(term,v) and r.quote(r.eval(term),0)==r.quote(r.eval(v),0),'recursor reduction')
            recs+=1
    simple_count=0
    for seed,j,a,t,wrong in m.simple_vectors():
        require(m.simple_infer(t)==a and a!=wrong,'simple inference model')
        term=m.embed_term(t); typ=m.embed_ty(a); q=s.Kernel(); r=ref.Oracle()
        q.add('simple_probe',s.Decl('def',typ,term)); r.add('simple_probe',s.Decl('def',typ,term))
        for checker in (s.Kernel(),ref.Oracle()):
            require(result_of(checker.add,('simple_wrong',s.Decl('def',m.embed_ty(wrong),term)))=='REJECT','simple false claim admitted')
        require(m.simple_infer(('app',('zero',),t)) is None,'nonfunction simple application')
        for checker in (s.Kernel(),ref.Oracle()):
            require(result_of(checker.add,('simple_bad',s.Decl('def',typ,s.app(s.const('Nat.zero'),term))))=='REJECT','simple nonfunction admitted')
        simple_count+=1
    return {'simple_typed_controls':simple_count,'simple_negative_controls':2*simple_count,'version':VERSION,'arithmetic_sha256':sha(dag.encode(k.env)),'declarations':len(entries),'theorems':len(fps),'fingerprints':fps,'kernel_work':k.total_steps,'oracle_work':o.steps,'primitive_schema_matches':len(prim),'counts':counter,'negative_controls':rejected,'recursor_computation_checks':recs,'untyped_conversion_boundary':'OBSERVED','universal_lean_proofs':'UNVERIFIED','python_implementation_soundness':'UNPROVEN'}

def lean_term(t):
    k=t[0]
    if k=='s': return f'(.sort {t[1]})'
    if k=='v': return f'(.var {t[1]})'
    if k=='c':
        n=t[1]; p={'Nat':'.nat','Nat.zero':'.zero','Nat.succ':'.succ'}.get(n)
        if n.startswith('Nat.rec.'): p=f'(.rec {int(n.split(".")[-1])})'
        return f'(.cn {p if p else "(.user "+json.dumps(n)+")"})'
    return '('+{'p':'.pi','l':'.lam','a':'.app'}[k]+' '+lean_term(t[1])+' '+lean_term(t[2])+')'

def lean_simple_ty(a):
    return '.nat' if a==m.TN else '(.arr '+lean_simple_ty(a[1])+' '+lean_simple_ty(a[2])+')'
def lean_simple_term(t):
    k=t[0]
    if k=='v': return f'(.var {t[1]})'
    if k in ('zero','succ'): return '.'+k
    if k=='lam': return '(.lam '+lean_simple_ty(t[1])+' '+lean_simple_term(t[2])+')'
    return '(.app '+lean_simple_term(t[1])+' '+lean_simple_term(t[2])+')'

def fixture_source():
    entries=rd.read_fixture((HERE/'arithmetic.sld').read_bytes()); names=[]
    lines=['\nnamespace SeedLeanFormal','open Term','set_option maxHeartbeats 4000000','-- Generated concrete model correspondence fixtures.']
    for i,(n,d) in enumerate(entries):
        kind='.thm' if d.kind=='theorem' else '.defn'
        lines.append(f'def fixtureDecl{i} : Decl := ⟨{kind}, {lean_term(d.typ)}, {lean_term(d.value)}⟩')
        context='['+', '.join(json.dumps(x) for x in names)+']'
        lines.append(f'example : preflight {context} {json.dumps(n)} fixtureDecl{i} = true := by decide')
        names.append(n)
    for idx,(seed,j,n,dep,a,c,body,arg) in enumerate(m.vectors(5)):
        x=m.named_lift(body,n+dep+1,a,c); y=m.named_subst(body,arg,n,dep)
        lines.append(f'example : lift {a} {c} {lean_term(body)} = {lean_term(x)} := by decide')
        lines.append(f'example : subst {lean_term(arg)} {dep} {lean_term(body)} = {lean_term(y)} := by decide')
    for u in (0,1,2,32):
        lines.append(f'example : recType {u} = {lean_term(s.primitive_type(f"Nat.rec.{u}"))} := by decide')
    for seed,j,a,t,wrong in m.simple_vectors(5):
        x=lean_simple_term(t)
        lines.append(f'example : simpleCheck {x} {lean_simple_ty(a)} = true := by decide')
        lines.append(f'example : simpleCheck {x} {lean_simple_ty(wrong)} = false := by decide')
    lines.extend(['example : preflight [] "bad" ⟨.defn, natT, .var 0⟩ = false := by decide',
        'example : preflight [] "bad" ⟨.defn, natT, .cn (.user "missing")⟩ = false := by decide',
        'example : preflight ["bad"] "bad" ⟨.defn, natT, zeroT⟩ = false := by decide',
        '-- Structural preflight alone cannot establish type correctness.',
        'example : preflight [] "wrongType" ⟨.defn, natT, .sort 0⟩ = true := by decide',
        'end SeedLeanFormal',f'#eval IO.println "{MARKER}"',''])
    return (HERE/'SeedLeanFormal.lean').read_bytes()+('\n'.join(lines)).encode('utf8')

def validate_formal_log(rc,out,err):
    require(len(out)+len(err)<=4*1024*1024,'formal log limit')
    text=(out+b'\n'+err).decode('utf8','replace')
    if rc!=0 and re.search('heartbeat|recursion depth|out of memory|timeout',text,re.I): raise Abstain('Lean resource exhaustion: '+text[-12000:])
    require(rc==0,'Lean nonzero exit:\n'+text[-16000:])
    require(not re.search(r'(?:^|:\s*)(?:error|warning):',text,re.M|re.I),'Lean diagnostics:\n'+text[-16000:])
    require('sorryAx' not in text,'untrusted sorryAx detected')
    # Require exact ordered audit records, and whitelist only Lean's standard axioms.
    observed=[]
    axiom_map={}
    for line in text.splitlines():
        msg=line.split(': info: ',1)[-1].strip().removeprefix('info: ')
        ma=re.fullmatch(r"'SeedLeanFormal\.([A-Za-z_]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg)
        if ma:
            n=ma[1]; axioms=[] if ma[3] is None else [x.strip() for x in ma[3].split(',')]
            require(set(axioms)<= {'propext','Classical.choice','Quot.sound'},'unexpected axiom: '+str(axioms))
            observed.append(n); axiom_map[n]=axioms
        elif msg in ('SEEDLEAN07_FORMAL_SPEC_COMPLETE',MARKER): observed.append(msg)
    require(observed==list(THEOREMS)+['SEEDLEAN07_FORMAL_SPEC_COMPLETE',MARKER],'missing, duplicate, or misordered formal audit records')
    return text

def native(exe='lean',timeout=420):
    require(1<=timeout<=3600,'timeout limit')
    path=shutil.which(exe)
    if not path: raise Abstain('Lean unavailable; formal proofs UNVERIFIED')
    path=str(Path(path).absolute()); start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='seedlean07_') as td:
        try:
            rc,o,e=direct.process(path,['--version'],timeout,td)
            version=o.decode('utf8','replace').strip()
            if rc!=0 or not version.startswith('Lean (version 4.36.0,'): raise Abstain('Lean 4.36.0 required: '+version)
            data=fixture_source(); p=Path(td)/'FormalAudit.lean'; p.write_bytes(data)
            rc,o,e=direct.process(path,[str(p)],timeout,td)
        except direct.Abstain as ex: raise Abstain(str(ex)) from ex
        text=validate_formal_log(rc,o,e)
        return {'formal_specification':'ACCEPT','theorems':list(THEOREMS),'lean_version':version,'source_sha256':sha(data),'stdout_sha256':sha(o),'stderr_sha256':sha(e),'elapsed_s':time.monotonic()-start,'transcript_utf8':text,'python_implementation_soundness':'UNPROVEN','external_meaning':'UNVERIFIED'}

def main():
    for stream in (sys.stdout,sys.stderr):
        if hasattr(stream,'reconfigure'): stream.reconfigure(encoding='utf8',errors='backslashreplace')
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION)
    sub=p.add_subparsers(dest='mode',required=True)
    q=sub.add_parser('check'); q.add_argument('--per-seed',type=int,default=128)
    q=sub.add_parser('generate'); q.add_argument('-o',required=True)
    q=sub.add_parser('native'); q.add_argument('--lean-exe',default='lean'); q.add_argument('--timeout',type=int,default=420); q.add_argument('--receipt')
    a=p.parse_args()
    try:
        if a.mode=='check': out=audit(a.per_seed)
        elif a.mode=='generate':
            data=fixture_source(); f=Path(a.o); require(not f.exists(),'output exists'); dag.atomic_write(f,data); out={'generated_bytes':len(data),'source_sha256':sha(data),'native':'UNVERIFIED'}
        else:
            if a.receipt: require(not Path(a.receipt).exists(),'receipt already exists')
            out=native(a.lean_exe,a.timeout)
            if a.receipt: dag.atomic_write(a.receipt,(json.dumps(out,sort_keys=True,ensure_ascii=False)+'\n').encode())
            out={k:v for k,v in out.items() if k!='transcript_utf8'}
        print(json.dumps(out,sort_keys=True,ensure_ascii=False)); return 0
    except (Abstain,RecursionError,MemoryError) as e: print('ABSTAIN:',e); return 2
    except (Failure,s.Reject,ValueError,OSError) as e: print('REJECT:',e); return 1
if __name__=='__main__': sys.exit(main())
