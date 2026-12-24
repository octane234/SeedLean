#!/usr/bin/env python3
"""Native candidate audit: append to exact v0.8.2 validated source.
A receipt is locally reported evidence, not a cryptographic attestation.
"""
import argparse,json,re,shutil,sys,tempfile,time,math
from pathlib import Path
import binder_fixtures as fx
import seedlean_binder as nat
import seedlean_refine as r
import seedlean_direct as direct
import seedlean_refine_stream as stream
import naturality_audit as prior
import verify_windows_evidence_v082 as historical

H=Path(__file__).resolve().parent
EXT='TypedBinderAlgebra_v083.lean'
SPEC='SEEDLEAN083_BINDER_SPEC_COMPLETE'
FIXTURES='SEEDLEAN083_BINDER_FIXTURES_COMPLETE'
THEOREMS=('lift_succ', 'upSub_vars', 'psub_vars', 'ren_map', 'ren_id', 'psub_closed', 'ren_closed', 'ren_up_lift', 'psub_up_lift', 'psub_subst0', 'ren_subst0', 'psub_conversion', 'ren_conversion', 'renaming_id', 'renaming_head', 'renaming_up', 'renaming_comp', 'ren_typing', 'head_weakening', 'wellformed_head_weakening', 'typedSub_id', 'typedSub_of_renaming', 'typedSub_up', 'psub_typing', 'typedSub_comp', 'wellformed_binder_extension', 'typedSub_head', 'head_substitution', 'typed_root_beta', 'ctxLookup_exists', 'finite_images_typed', 'finite_map_transport', 'unshifted_head_counterexample', 'unshifted_image_counterexample', 'illformed_extension_counterexample')
need,cap=r.need,r.cap
lt,lc=prior.lt,prior.lc

def fixture_source():
    lines=['','namespace SeedLeanFormal.Binder083','open SeedLeanFormal Dependent080 Context081 Naturality082',
           'set_option maxHeartbeats 8000000','set_option maxRecDepth 4096']
    def ex(lhs,rhs): lines.append(f'example : {lhs} = {rhs} := by decide')
    def im(xs): return '(imageFn '+lc(xs)+')'
    def ck(g,h,ims,t,a): return 'mapCheck [] 101 '+' '.join([lc(g),lc(h),lc(ims),lt(t),lt(a)])
    for label,q in [*fx.positive(),*fx.seeded(2)]:
        t,a,images,g,h,dom=fx.expected(q)
        st,sa=(q['body'],q['body_type']) if q['mode'] in ('extend','beta') else (q['term'],q['type'])
        lines.append('-- '+label)
        ex(ck(g,h,images,st,sa),'true')
        ex(f'mapAt {im(images)} 0 {lt(st)}',lt(t))
        ex(f'mapAt {im(images)} 0 {lt(sa)}',lt(a))
        if q['mode']=='extend':
            ex(f'psub (upSub {im(q["images"])}) {lt(st)}',lt(t))
            ex(f'psub (upSub {im(q["images"])}) {lt(sa)}',lt(a))
        if q['mode']=='weakening':
            ex(f'lift 1 0 {lt(st)}',lt(t))
        # Exercise the new endpoint-free theorem on the fixed positive cases.
        if not label[0].isdigit():
            lines.append(f'example : HasType [] {lc(h)} {lt(t)} {lt(a)} := by')
            lines.append(f'  exact finite_map_transport [] 101 {lc(g)} {lc(h)} {lc(images)} {lt(st)} {lt(sa)} CheckedEnv.empty')
            lines.append(f'    (exactAt_sound [] 101 {lc(g)} {lt(st)} {lt(sa)} (by decide)) (by decide) (by decide)')
    for seed,j,ns,nt,depth,images in fx.syntax_cases(4):
        expected=fx.syntax_one(ns,nt,depth,images); s=im(images)
        for _ in range(depth): s=f'(upSub {s})'
        lines.append(f'-- named extension {seed}/{j}')
        for i,x in enumerate(expected): ex(f'{s} {i}',lt(x))
    lines.extend(['end SeedLeanFormal.Binder083',f'#eval IO.println "{FIXTURES}"',''])
    return '\n'.join(lines).encode('utf8')

def source_bytes():
    base=prior.source_bytes()
    need(len(base)==historical.SOURCE_BYTES and r.sha(base)==historical.SOURCE_SHA,'validated 0.8.2 source identity')
    need(base==(H/'SeedLean082_NaturalityAudit.lean').read_bytes(),'validated combined source')
    src=base+b'\n'+(H/EXT).read_bytes()+b'\n'+fixture_source()
    cap(len(src)<=r.MAX_FILE,'native source bytes')
    return src

def counts():
    return {'baseline_theorems':115,'baseline_examples':907,
            'new_theorem_candidates':len(THEOREMS),'new_examples':fixture_source().count(b'example : ')}
def audit_names(): return prior.audit_names()+['SeedLeanFormal.Binder083.'+n for n in THEOREMS]+[SPEC,FIXTURES]

def validate_native(rc,out,err):
    cap(len(out)+len(err)<=4*1024*1024,'native log limit')
    txt=(out+b'\n'+err).decode('utf8','strict')
    if rc!=0 and re.search('heartbeat|recursion depth|out of memory|timeout',txt,re.I):
        raise r.Abstain('native resources exhausted: '+txt[-12000:])
    need(rc==0 and not re.search(r'(?:^|:\s*)(?:error|warning):',txt,re.M|re.I),'native diagnostics:\n'+txt[-20000:])
    need('sorryAx' not in txt,'untrusted sorryAx')
    seen=[]; amap={}; markers={x for x in audit_names() if x.startswith('SEEDLEAN')}
    for line in txt.splitlines():
        msg=line.split(': info: ',1)[-1].strip().removeprefix('info: ')
        ma=re.fullmatch(r"'(SeedLeanFormal\.[A-Za-z0-9_.]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg)
        if ma:
            n=ma[1]; ax=[] if ma[3] is None else [x.strip() for x in ma[3].split(',')]
            need(set(ax)<=prior.prior.AXIOMS and len(set(ax))==len(ax),'unapproved/repeated axiom')
            seen.append(n); amap[n]=ax
        elif msg in markers: seen.append(msg)
    need(seen==audit_names(),'missing, repeated, unexpected or misordered audit')
    hist=historical.read_pinned(historical.RECEIPT,historical.RECEIPT_SHA)
    need(len(hist['axioms'])==115 and all(set(amap[n])==set(a) for n,a in hist['axioms'].items()),'baseline axiom drift')
    return amap

def check():
    hist=historical.verify()
    src=source_bytes()
    return dict(version=nat.VERSION,counts=counts(),source_bytes=len(src),source_sha256=r.sha(src),
        historical_v082_evidence=hist,controls=fx.controls(),native_binder_specification='UNVERIFIED',
        declarative_typed_substitution='NATIVE_PENDING',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')

def native(exe='lean',timeout=420):
    cap(r.integer(timeout,1,420),'native timeout limit')
    exe=shutil.which(exe)
    if not exe: raise r.Abstain('Lean unavailable; native binder UNVERIFIED')
    exe=str(Path(exe).absolute()); src=source_bytes()
    historical.verify()
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='seedlean083_native_') as td:
        try:
            rc,o,e=direct.process(exe,['--version'],min(30,timeout),td)
            v=o.decode('utf8','strict').strip()
            cap(rc==0 and v.startswith('Lean (version 4.36.0,'),'Lean 4.36.0 required')
            p=Path(td)/'BinderAudit.lean'; p.write_bytes(src)
            left=int(timeout-(time.monotonic()-start)); cap(left>=1,'native time exhausted')
            rc,o,e=direct.process(exe,[str(p)],left,td)
        except direct.Abstain as ex: raise r.Abstain(str(ex)) from ex
        amap=validate_native(rc,o,e)
    return dict(version=nat.VERSION,native_binder_specification='ACCEPT',lean_version=v,
        counts=counts(),new_theorems=list(THEOREMS),axioms=amap,source_sha256=r.sha(src),source_bytes=len(src),
        stdout_sha256=r.sha(o),stderr_sha256=r.sha(e),stdout_utf8=o.decode('utf8'),stderr_utf8=e.decode('utf8'),
        elapsed_s=time.monotonic()-start,historical_v082_receipt_sha256=historical.RECEIPT_SHA,
        declarative_typed_substitution='ACCEPT_IN_FROZEN_CALCULUS',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')

def receipt_consistency(rec):
    src=source_bytes()
    need(rec['version']==nat.VERSION and rec['source_sha256']==r.sha(src) and rec['source_bytes']==len(src),'source identity')
    need(rec['historical_v082_receipt_sha256']==historical.RECEIPT_SHA,'historical binding')
    need(rec['lean_version'].startswith('Lean (version 4.36.0,') and rec['counts']==counts()
        and rec['new_theorems']==list(THEOREMS),'native metadata')
    need(type(rec['elapsed_s']) in (int,float) and math.isfinite(rec['elapsed_s']) and 0<rec['elapsed_s']<=420,'elapsed time')
    for k,v in [('native_binder_specification','ACCEPT'),('declarative_typed_substitution','ACCEPT_IN_FROZEN_CALCULUS'),
                ('python_implementation_soundness','UNPROVEN'),('external_meaning','UNVERIFIED')]:
        need(rec[k]==v,'status boundary')
    o,e=(rec[k+'_utf8'].encode('utf8') for k in ('stdout','stderr'))
    need(r.sha(o)==rec['stdout_sha256'] and r.sha(e)==rec['stderr_sha256'],'log hashes')
    amap=validate_native(0,o,e); need(amap==rec['axioms'],'axiom map')
    return dict(receipt_consistency='ACCEPT',historical_native_binder_specification='ACCEPT',
        native_execution_repeated_here=False,receipt_is_cryptographic_attestation=False,
        total_axiom_audits=len(amap),sorryAx_dependent_theorems=0,axiom_free_theorems=sum(not a for a in amap.values()),
        counts=counts(),source_sha256=r.sha(src),declarative_typed_substitution='ACCEPT_IN_FROZEN_CALCULUS',python_implementation_soundness='UNPROVEN')

def main():
    p=argparse.ArgumentParser(description=__doc__); s=p.add_subparsers(dest='cmd',required=True)
    s.add_parser('check'); g=s.add_parser('generate'); g.add_argument('-o',required=True)
    n=s.add_parser('native'); n.add_argument('--lean-exe',default='lean'); n.add_argument('--timeout',type=int,default=420); n.add_argument('--receipt')
    t=s.add_parser('receipt'); t.add_argument('path')
    a=p.parse_args()
    try:
        if a.cmd=='check': out=check()
        elif a.cmd=='generate':
            src=source_bytes(); stream.atomic_stream(a.o,lambda f:f.write(src))
            out=dict(source_bytes=len(src),source_sha256=r.sha(src),native_binder_specification='UNVERIFIED')
        elif a.cmd=='receipt':
            out=receipt_consistency(json.loads(r.read(a.path,8*1024*1024),object_pairs_hook=r.no_duplicates))
        else:
            if a.receipt: need(not Path(a.receipt).exists(),'receipt already exists')
            out=native(a.lean_exe,a.timeout)
            if a.receipt: stream.atomic_stream(a.receipt,lambda f:f.write(r.canonical(out)+b'\n'))
            out={k:v for k,v in out.items() if k not in ('stdout_utf8','stderr_utf8')}
        print(json.dumps(out,sort_keys=True)); return 0
    except (r.Abstain,MemoryError,RecursionError) as ex: print('ABSTAIN:',ex); return 2
    except (r.Failure,ValueError,KeyError,TypeError,AttributeError,OSError,UnicodeError) as ex: print('REJECT:',ex); return 1
if __name__=='__main__':
    for f in (sys.stdout,sys.stderr):
        if hasattr(f,'reconfigure'): f.reconfigure(encoding='utf8',errors='backslashreplace')
    sys.exit(main())
