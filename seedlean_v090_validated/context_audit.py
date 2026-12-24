#!/usr/bin/env python3
"""Deterministic candidate Lean audit extending the exact validated 0.8 source.
Native success requires pinned Lean, exit 0, ordered audits, original axiom maps,
all markers, and no errors/warnings/sorryAx. Historical evidence is separate.
"""
import argparse
import json
import re
import shutil
import sys
import tempfile
import time
from pathlib import Path
import context_fixtures as fx
import seedlean_context as c
import seedlean_refine as r
import seedlean_direct as direct
import seedlean_refine_stream as stream
import dependent_audit as prior
import verify_native_receipt_v080 as historical

H=Path(__file__).resolve().parent
EXT='ContextAlgebra_v081.lean'
SPEC='SEEDLEAN081_CONTEXT_SPEC_COMPLETE'
FIXTURES='SEEDLEAN081_CONTEXT_FIXTURES_COMPLETE'
THEOREMS=(
    'map_scope',
    'map_above_scope',
    'map_lift',
    'map_identity',
    'map_head_subst',
    'ctxLookup_append',
    'typing_tail_weakening',
    'wellformed_tail_append',
    'subst_lift_cancel',
    'head_variable_beta',
    'map_sort',
    'map_constant',
    'map_pi',
    'map_lam',
    'map_app',
    'map_conv',
    'exactAt_sound',
    'exactForm_sound',
    'exactWF_sound',
    'checkImages_sound',
    'checked_image_lookup',
    'mapCheck_sound',
    'checked_map_variable',
    'checked_map_regularity',
    'checked_map_scopes',
    'betaCheck_sound',
    'scoped_bad_context',
    'wrong_typed_image',
)
AXIOMS=prior.AXIOMS
need,cap=r.need,r.cap
lt=prior.lean_term; lc=prior.lean_ctx

def fixture_source():
    lines=['','namespace SeedLeanFormal.Context081','set_option maxHeartbeats 8000000']
    # All fixtures are fixed in source; user files are never transpiled into Lean.
    for name,q,expected in fx.cases():
        if q['mode']=='map':
            expr='mapCheck [] 101 '+ ' '.join([lc(q['source']),lc(q['target']),lc(q['images']),lt(q['term']),lt(q['type'])])
        else:
            expr='betaCheck [] 101 '+ ' '.join([lc(q['target']),lt(q['domain']),lt(q['body']),lt(q['body_type']),lt(q['argument'])])
        lines.extend([f'-- {name}',f'example : {expr} = {str(expected).lower()} := by decide'])
    # Independent named-binder model provides expected syntax, not the new map function.
    for seed,j,n,m,t,imgs in fx.syntax_cases(8):
        expected=fx.named_parallel(t,imgs,n,m)
        lines.append(f'-- syntax {seed}/{j}')
        lines.append(f'example : mapAt (imageFn {lc(imgs)}) 0 {lt(t)} = {lt(expected)} := by decide')
    lines.extend(['end SeedLeanFormal.Context081',f'#eval IO.println "{FIXTURES}"',''])
    return '\n'.join(lines).encode('utf8')

def source_bytes():
    base=prior.source_bytes()
    need(len(base)==historical.SOURCE_BYTES and r.sha(base)==historical.SOURCE_SHA256,'validated baseline source')
    need(base==(H/'SeedLean080_DependentAudit.lean').read_bytes(),'baseline combined source')
    src=base+b'\n'+(H/EXT).read_bytes()+b'\n'+fixture_source()
    cap(len(src)<=r.MAX_FILE,'context generated source limit')
    return src

def audit_names():
    return prior.audit_names()+['SeedLeanFormal.Context081.'+n for n in THEOREMS]+[SPEC,FIXTURES]

def validate_native(rc,out,err):
    cap(len(out)+len(err)<=4*1024*1024,'native log limit')
    text=(out+b'\n'+err).decode('utf8','strict')
    if rc!=0 and re.search('heartbeat|recursion depth|out of memory|timeout',text,re.I):
        raise r.Abstain('native resources exhausted: '+text[-12000:])
    need(rc==0 and not re.search(r'(?:^|:\s*)(?:error|warning):',text,re.M|re.I),'native diagnostics:\n'+text[-16000:])
    need('sorryAx' not in text,'untrusted sorryAx')
    seen=[]; amap={}
    markers={n for n in audit_names() if n.startswith('SEEDLEAN')}
    for line in text.splitlines():
        msg=line.split(': info: ',1)[-1].strip().removeprefix('info: ')
        ma=re.fullmatch(r"'(SeedLeanFormal\.[A-Za-z0-9_.]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg)
        if ma:
            n=ma[1]; ax=[] if ma[3] is None else [a.strip() for a in ma[3].split(',')]
            need(set(ax)<=AXIOMS and len(set(ax))==len(ax),'unapproved/repeated axiom')
            seen.append(n); amap[n]=ax
        elif msg in markers: seen.append(msg)
    need(seen==audit_names(),'missing, repeated, unexpected or misordered audits')
    hist=json.loads((H/historical.RECEIPT).read_bytes())
    need(r.sha((H/historical.RECEIPT).read_bytes())==historical.RECEIPT_SHA256,'historical receipt identity')
    need(all(set(amap[n])==set(v) for n,v in hist['axioms'].items()),'baseline axiom audit drift')
    return amap

def counts():
    return {'baseline_theorems':51,'new_theorem_candidates':len(THEOREMS),
        'baseline_examples':338,'new_examples':fixture_source().count(b'example : ')}

def check():
    hist=historical.verify()
    results=fx.controls()
    src=source_bytes()
    return {'version':c.VERSION,'historical_v080_receipt':hist,
        'candidate_counts':counts(),'generated_source_sha256':r.sha(src),'generated_source_bytes':len(src),
        'positive_cases':results['positive_cases'],'negative_cases':results['negative_cases'],
        'independent_named_cases':results['named_syntax_cases'],
        'native_context_specification':'UNVERIFIED','general_typed_substitution':'UNPROVEN',
        'python_implementation_soundness':'UNPROVEN'}

def native(exe='lean',timeout=420):
    cap(r.integer(timeout,1,420),'native timeout limit')
    exe=shutil.which(exe)
    if not exe: raise r.Abstain('Lean unavailable; context theorems UNVERIFIED')
    exe=str(Path(exe).absolute()); src=source_bytes(); start=time.monotonic()
    historical.verify()
    with tempfile.TemporaryDirectory(prefix='seedlean081_native_') as td:
        try:
            rc,o,e=direct.process(exe,['--version'],min(30,timeout),td)
            v=o.decode('utf8','strict').strip()
            cap(rc==0 and v.startswith('Lean (version 4.36.0,'),'Lean 4.36.0 required')
            p=Path(td)/'ContextAudit.lean'; p.write_bytes(src)
            left=int(timeout-(time.monotonic()-start)); cap(left>=1,'native time exhausted')
            rc,o,e=direct.process(exe,[str(p)],left,td)
        except direct.Abstain as ex: raise r.Abstain(str(ex)) from ex
        amap=validate_native(rc,o,e)
    return {'version':c.VERSION,'native_context_specification':'ACCEPT',
        'lean_version':v,'counts':counts(),'new_theorems':list(THEOREMS),'axioms':amap,
        'source_sha256':r.sha(src),'source_bytes':len(src),
        'stdout_sha256':r.sha(o),'stderr_sha256':r.sha(e),
        'stdout_utf8':o.decode('utf8'),'stderr_utf8':e.decode('utf8'),
        'elapsed_s':time.monotonic()-start,'historical_v080_receipt_sha256':historical.RECEIPT_SHA256,
        'general_typed_substitution':'UNPROVEN','python_implementation_soundness':'UNPROVEN',
        'external_meaning':'UNVERIFIED'}

def main():
    p=argparse.ArgumentParser(description=__doc__); sub=p.add_subparsers(dest='cmd',required=True)
    sub.add_parser('check')
    q=sub.add_parser('generate'); q.add_argument('-o',required=True)
    q=sub.add_parser('native'); q.add_argument('--lean-exe',default='lean'); q.add_argument('--timeout',type=int,default=420); q.add_argument('--receipt')
    a=p.parse_args()
    try:
        if a.cmd=='check': out=check()
        elif a.cmd=='generate':
            src=source_bytes(); stream.atomic_stream(a.o,lambda f:f.write(src))
            out={'source_bytes':len(src),'source_sha256':r.sha(src),'native_context_specification':'UNVERIFIED'}
        else:
            if a.receipt: need(not Path(a.receipt).exists(),'receipt already exists')
            out=native(a.lean_exe,a.timeout)
            if a.receipt: stream.atomic_stream(a.receipt,lambda f:f.write(r.canonical(out)+b'\n'))
            out={k:v for k,v in out.items() if k not in ('stdout_utf8','stderr_utf8')}
        print(json.dumps(out,sort_keys=True)); return 0
    except (r.Abstain,MemoryError,RecursionError) as ex: print('ABSTAIN:',ex); return 2
    except (r.Failure,ValueError,OSError,UnicodeError) as ex: print('REJECT:',ex); return 1

if __name__=='__main__':
    for f in (sys.stdout,sys.stderr):
        if hasattr(f,'reconfigure'): f.reconfigure(encoding='utf8',errors='backslashreplace')
    sys.exit(main())
