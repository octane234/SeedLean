#!/usr/bin/env python3
"""Deterministic v0.8 Lean source generation, historical evidence audit, and
strict native validation. Never execute supplied Lean source or supplied receipts.
"""
import argparse
import hashlib
import json
import re
import shutil
import sys
import tempfile
import time
import zipfile
from pathlib import Path
import seedlean as s
import seedlean_refine as r
import seedlean_refine_stream as stream
import seedlean_direct as direct
import formal_audit as fa
import reference_interop as oracle
import dependent_fixtures as fx
import seedlean_dependent as dep

H=Path(__file__).resolve().parent
BASE='SeedLean07_FormalAudit_v2.lean'
EXT='DependentSoundness_v080.lean'
SPEC_MARKER='SEEDLEAN080_DEPENDENT_SPEC_COMPLETE'
FIXTURE_MARKER='SEEDLEAN080_DEPENDENT_FIXTURES_COMPLETE'
THEOREMS=(
    'ctxLookup_tail_scope','ctxLookup_lift_scope','lookup_member','primitive_closed',
    'checked_global_scope','typing_result_scope','checked_typing_scopes',
    'wellformed_context_scope','checked_wellformed_typing_scopes',
    'typed_conversion_scopes','typed_conversion_symm','typed_conversion_trans',
    'erased_open_not_typed','extends_refl','extends_trans','fresh_extension',
    'global_type_transport','conversion_transport','typing_transport','wellformed_context_transport','checked_member_typing',
    'exact_infer_sound','exact_admission_sound','exact_extension_sound',
)
AXIOMS={'propext','Quot.sound','Classical.choice'}
EVIDENCE_SHA='6ab2e44d40642a1c178d8d90849947e6f767259bb937fdaf09afd76a3fd99bef'
NEED=r.need; CAP=r.cap

def lean_term(t):
    k=t[0]
    if k=='s': return f'(.sort {t[1]})'
    if k=='v': return f'(.var {t[1]})'
    if k=='c':
        n=t[1]; c={'Nat':'.nat','Nat.zero':'.zero','Nat.succ':'.succ'}.get(n)
        if c is None:
            c=f'(.natRec {n.rsplit(".",1)[1]})' if s.REC_NAME.fullmatch(n) else f'(.user {json.dumps(n)})'
        return f'(.cn {c})'
    return '('+{'p':'.pi','l':'.lam','a':'.app'}[k]+' '+lean_term(t[1])+' '+lean_term(t[2])+')'

def lean_decl(d):
    return f'⟨.{ "thm" if d.kind=="theorem" else "defn"}, {lean_term(d.typ)}, {lean_term(d.value)}⟩'

def lean_env(e):
    return '['+', '.join(f'({json.dumps(n)}, {lean_decl(d)})' for n,d in reversed(tuple(e.items())))+']'

def lean_ctx(g):
    return '['+', '.join(map(lean_term,g))+']'

def fixture_source():
    lines=['','namespace SeedLeanFormal.Dependent080','set_option maxHeartbeats 8000000']
    for label,e,fuel,g,t,a in fx.inference_cases():
        # Fixed names generated internally, no interpolation of user input.
        rhs='none' if a is None else '(some '+lean_term(a)+')'
        lines.append(f'-- {label}')
        lines.append(f'example : exactType {lean_env(e)} {fuel} {lean_ctx(g)} {lean_term(t)} = {rhs} := by decide')
    for label,e,fuel,n,d,expected in fx.admissions():
        lines.append(f'-- {label}')
        lines.append(f'example : exactCheck {lean_env(e)} {fuel} {json.dumps(n)} {lean_decl(d)} = {str(expected).lower()} := by decide')
    lines.extend(['end SeedLeanFormal.Dependent080',f'#eval IO.println "{FIXTURE_MARKER}"',''])
    return '\n'.join(lines).encode('utf8')

def source_bytes():
    base=(H/BASE).read_bytes(); ext=(H/EXT).read_bytes()
    src=base+b'\n'+ext+b'\n'+fixture_source()
    CAP(len(src)<=r.MAX_FILE,'dependent Lean source size')
    return src

def exact_controls():
    counts={'inference_fixtures':0,'admission_fixtures':0,'closed_positive_dual':0,'open_scoped':0,'exact_none':0,'conversion_boundary':0}
    for label,e,fuel,g,t,expected in fx.inference_cases():
        a=dep.exact_type(e,g,t,fuel)
        NEED(a==expected,'fixture mismatch: '+label)
        counts['inference_fixtures']+=1
        if a is None: counts['exact_none']+=1
        elif g:
            counts['open_scoped']+=1
        else:
            k=s.Kernel(); o=oracle.Oracle()
            for n,d in e.items(): k.add(n,d); o.add(n,d)
            # Use two independently implemented kernels at the closed declaration boundary.
            probe=s.Decl('def',a,t); k.add('probe080',probe); o.add('probe080',probe)
            counts['closed_positive_dual']+=1
    for label,e,fuel,n,d,expected in fx.admissions():
        try: got=dep.exact_declaration(e,n,d,fuel,dep.Work())
        except r.Failure:
            if label!='duplicate_prefix': raise
            got=False
        NEED(got==expected,'admission fixture mismatch: '+label)
        if got:
            k=s.Kernel(); o=oracle.Oracle()
            for pn,pd in e.items(): k.add(pn,pd); o.add(pn,pd)
            k.add(n,d); o.add(n,d); counts['closed_positive_dual']+=1
        counts['admission_fixtures']+=1
    for k in (s.Kernel(),oracle.Oracle()):
        k.add('conversion_probe080',s.Decl('def',dep.N,fx.NEEDS_CONVERSION))
        counts['conversion_boundary']+=1
    for u in (0,1,2,32,9999):
        p=f'Nat.rec.{u}'
        NEED(dep.primitive_type(p)==s.primitive_type(p)==oracle.Oracle().primitive_type(p),'primitive schema')
    return counts

def baseline_evidence():
    """Historical receipt bytes are evidence, not executable or signed authority.
    Independently regenerate source and deterministic report fields."""
    path=H/'windows_native_v072_evidence.zip'
    data=r.read(path,65536)
    NEED(r.sha(data)==EVIDENCE_SHA,'Windows evidence archive digest')
    result=[]
    fixtures=[('identity','demo.sld',['identity']),('add_comm','arithmetic.sld',['add_comm']),('arithmetic','arithmetic.sld',[])]
    with zipfile.ZipFile(path) as z,tempfile.TemporaryDirectory(prefix='seedlean080_evidence_') as td:
        NEED(z.namelist()==[f'windows_hotfix_{a}.json' for a,_,_ in fixtures] and z.testzip() is None,'evidence members')
        for name,parent,targets in fixtures:
            member=f'windows_hotfix_{name}.json'; b=z.read(member)
            rec=json.loads(b,object_pairs_hook=r.no_duplicates)
            local=stream.source(r.read(H/parent),H/(name+'_refinement.srx'),Path(td)/(name+'.lean'),targets)
            # SQLite page layout is intentionally not a cross-platform invariant.
            exclude={'native_formal_replay','index_bytes'}
            keys=[k for k in local if k not in exclude]
            NEED(all(rec.get(k)==local[k] for k in keys),'historical receipt semantic mismatch: '+name)
            NEED(rec['native_formal_replay']=='ACCEPT' and rec['lean_version'].startswith('Lean (version 4.36.0,')
                 and rec['python_implementation_soundness']=='UNPROVEN','historical native status')
            expected={'SeedLeanFormal.'+n for n in fa.THEOREMS}|{'SeedLeanFormal.Refinement071.'+n for n in local['audits']}
            NEED(set(rec['axioms'])==expected and all(set(a)<=AXIOMS for a in rec['axioms'].values()),'historical axiom audit')
            if name=='arithmetic': NEED(rec['fingerprints']==fa.frozen_fps(),'historical fingerprints')
            result.append({'fixture':name,'receipt_sha256':r.sha(b),'source_sha256':local['source_sha256'],
                'elapsed_s':rec['elapsed_s'],'declarations':local['declarations'],'theorems':local['theorems'],
                'audits':len(expected),'deterministic_fields_matched':len(keys),'historical_native_status':'ACCEPT',
                'index_bytes_reported':rec['index_bytes']})
    return {'archive_sha256':r.sha(data),'receipts':result,'evidence_consistency':'ACCEPT',
            'native_execution_repeated_here':False}

def check():
    return {'version':dep.VERSION,'fixtures':exact_controls(),'historical_evidence':baseline_evidence(),
            'generated_source_sha256':r.sha(source_bytes()),'generated_source_bytes':len(source_bytes()),
            'dependent_theorem_candidates':list(THEOREMS),'native_dependent_status':'UNVERIFIED',
            'python_implementation_soundness':'UNPROVEN'}

def audit_names():
    return (['SeedLeanFormal.'+n for n in fa.THEOREMS]+['SEEDLEAN07_FORMAL_SPEC_COMPLETE','SEEDLEAN07_FORMAL_FIXTURES_COMPLETE']+
            ['SeedLeanFormal.Dependent080.'+n for n in THEOREMS]+[SPEC_MARKER,FIXTURE_MARKER])

def validate_native(rc,out,err):
    CAP(len(out)+len(err)<=4*1024*1024,'dependent native log limit')
    text=(out+b'\n'+err).decode('utf8','strict')
    if rc!=0 and re.search('heartbeat|recursion depth|out of memory|timeout',text,re.I):
        raise r.Abstain('native resources exhausted: '+text[-12000:])
    NEED(rc==0 and not re.search(r'(?:^|:\s*)(?:error|warning):',text,re.M|re.I),'native diagnostics:\n'+text[-16000:])
    NEED('sorryAx' not in text,'untrusted sorryAx')
    seen=[]; amap={}
    markers={'SEEDLEAN07_FORMAL_SPEC_COMPLETE','SEEDLEAN07_FORMAL_FIXTURES_COMPLETE',SPEC_MARKER,FIXTURE_MARKER}
    for line in text.splitlines():
        msg=line.split(': info: ',1)[-1].strip().removeprefix('info: ')
        ma=re.fullmatch(r"'(SeedLeanFormal\.[A-Za-z0-9_.]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg)
        if ma:
            n=ma[1]; axioms=[] if ma[3] is None else [a.strip() for a in ma[3].split(',')]
            NEED(set(axioms)<=AXIOMS and len(set(axioms))==len(axioms),'unapproved or repeated axiom')
            seen.append(n); amap[n]=axioms
        elif msg in markers: seen.append(msg)
    NEED(seen==audit_names(),'missing, repeated, unexpected or misordered audit records')
    return amap

def native(exe='lean',timeout=420):
    CAP(r.integer(timeout,1,420),'native timeout contract (max 420 s per invocation)')
    exe=shutil.which(exe)
    if not exe: raise r.Abstain('Lean unavailable; dependent proofs UNVERIFIED')
    exe=str(Path(exe).absolute())
    src=source_bytes(); start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='seedlean080_native_') as td:
        try:
            rc,o,e=direct.process(exe,['--version'],min(30,timeout),td)
            version=o.decode('utf8','strict').strip()
            CAP(rc==0 and version.startswith('Lean (version 4.36.0,'),'Lean 4.36.0 required')
            p=Path(td)/'DependentAudit.lean'; p.write_bytes(src)
            # Total wall-time cap includes version query and source write.
            left=int(timeout-(time.monotonic()-start))
            CAP(left>=1,'native time exhausted before verification')
            rc,o,e=direct.process(exe,[str(p)],left,td)
        except direct.Abstain as ex: raise r.Abstain(str(ex)) from ex
        ax=validate_native(rc,o,e)
    return {'version':dep.VERSION,'dependent_specification':'ACCEPT','lean_version':version,
            'dependent_theorems':list(THEOREMS),'baseline_theorems':list(fa.THEOREMS),
            'dependent_examples':len(list(fx.inference_cases()))+len(list(fx.admissions())),
            'axioms':ax,'source_sha256':r.sha(src),'source_bytes':len(src),
            'stdout_sha256':r.sha(o),'stderr_sha256':r.sha(e),
            'stdout_utf8':o.decode('utf8'),'stderr_utf8':e.decode('utf8'),
            'elapsed_s':time.monotonic()-start,'python_implementation_soundness':'UNPROVEN',
            'external_meaning':'UNVERIFIED'}

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__); sub=p.add_subparsers(dest='cmd',required=True)
    sub.add_parser('check')
    q=sub.add_parser('generate'); q.add_argument('-o',required=True)
    q=sub.add_parser('native'); q.add_argument('--lean-exe',default='lean'); q.add_argument('--timeout',type=int,default=420); q.add_argument('--receipt')
    a=p.parse_args(argv)
    try:
        if a.cmd=='check': out=check()
        elif a.cmd=='generate':
            src=source_bytes(); stream.atomic_stream(a.o,lambda f:f.write(src))
            out={'source_bytes':len(src),'source_sha256':r.sha(src),'dependent_specification':'UNVERIFIED'}
        else:
            if a.receipt: NEED(not Path(a.receipt).exists(),'receipt exists')
            out=native(a.lean_exe,a.timeout)
            if a.receipt: stream.atomic_stream(a.receipt,lambda f:f.write(r.canonical(out)+b'\n'))
            out={k:v for k,v in out.items() if k not in ('stdout_utf8','stderr_utf8')}
        print(json.dumps(out,sort_keys=True)); return 0
    except (r.Abstain,MemoryError,RecursionError) as e: print('ABSTAIN:',e); return 2
    except (r.Failure,s.Reject,OSError,UnicodeError,ValueError,zipfile.BadZipFile) as e: print('REJECT:',e); return 1

if __name__=='__main__':
    for f in (sys.stdout,sys.stderr):
        if hasattr(f,'reconfigure'): f.reconfigure(encoding='utf8',errors='backslashreplace')
    sys.exit(main())
