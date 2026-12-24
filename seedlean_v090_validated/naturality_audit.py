#!/usr/bin/env python3
"""Native candidate audit: append to exact v0.8.1 validated source.
A receipt is locally reported evidence, not a cryptographic attestation.
"""
import argparse,json,re,shutil,sys,tempfile,time,math
from pathlib import Path
import naturality_fixtures as fx
import seedlean_naturality as nat
import seedlean_refine as r
import seedlean_direct as direct
import seedlean_refine_stream as stream
import context_audit as prior
import verify_windows_evidence_v081 as historical

H=Path(__file__).resolve().parent
EXT='NaturalityAlgebra_v082.lean'
SPEC='SEEDLEAN082_NATURALITY_SPEC_COMPLETE'
FIXTURES='SEEDLEAN082_NATURALITY_FIXTURES_COMPLETE'
THEOREMS=(
'ren_congr','psub_congr','upRen_comp','ren_comp','ren_shift_up','upSub_ren',
'psub_ren','upRen_sub','ren_psub','psub_shift_up','upSub_comp','psub_comp',
'upSub_id','psub_id','composition_assoc','upRen_at','ren_lift','ren_succ',
'lift_same_cutoff','upSub_at','subAt_zero','psub_at','psub_map_zero','psub_head',
'psub_beta_natural','map_comp_zero','subAt_comp','map_comp','map_app_naturality',
'map_app_transport','map_conversion','checked_map_conversion','map_conv_transport',
'typed_composition_transport','capture_counterexample','sequential_counterexample')
need,cap=r.need,r.cap
lt,lc=prior.lt,prior.lc

def fixture_source():
    lines=['','namespace SeedLeanFormal.Naturality082','open SeedLeanFormal Context081 Dependent080',
           'set_option maxHeartbeats 8000000','set_option maxRecDepth 4096']
    im=lambda xs:'(imageFn '+lc(xs)+')'
    def ex(lhs,rhs): lines.append(f'example : {lhs} = {rhs} := by decide')
    def mapped(t,s): return f'(mapAt {im(s)} 0 {lt(t)})'
    def renfn(xs): return '(fun i => ((['+', '.join(str(x[1]) for x in xs)+'] : List Nat)[i]?).getD i)'
    for name,q in [*fx.positive(),*fx.seeded(6)]:
        t,a,images=fx.expected(q); s=q['sigma']; mode=q['mode']
        lines.append('-- '+name)
        if mode=='beta':
            x,b=q['argument'],q['body']
            ex(f'mapAt {im(s)} 0 (subst {lt(x)} 0 {lt(b)})',lt(t))
            ex(f'subst {mapped(x,s)} 0 (mapAt {im(s)} 1 {lt(b)})',lt(t))
        else:
            tau=q['tau']
            ex(f'mapAt {im(tau)} 0 {mapped(q["term"],s)}',lt(t))
            ex(f'mapAt {im(images)} 0 {lt(q["term"])}',lt(t))
            if mode=='rename':
                ex(f'ren {renfn(tau)} (ren {renfn(s)} {lt(q["term"])})',lt(t))
            if mode=='typed_compose':
                g,h,j=q['source'],q['middle'],q['target']
                def ck(g,h,s,t,a): return 'mapCheck [] 101 '+' '.join([lc(g),lc(h),lc(s),lt(t),lt(a)])
                mt=fx.np(q['term'],s,len(g),len(h)); ma=fx.np(q['type'],s,len(g),len(h))
                ex(ck(g,h,s,q['term'],q['type']),'true')
                ex(ck(h,j,tau,mt,ma),'true')
                ex(ck(g,j,images,q['term'],q['type']),'true')
                ex(f'mapAt {im(images)} 0 {lt(q["type"])}',lt(a))
    lines.extend(['end SeedLeanFormal.Naturality082',f'#eval IO.println "{FIXTURES}"',''])
    return '\n'.join(lines).encode('utf8')

def source_bytes():
    base=prior.source_bytes()
    need(len(base)==historical.SOURCE_BYTES and r.sha(base)==historical.SOURCE_SHA,'validated 0.8.1 source identity')
    need(base==(H/'SeedLean081_ContextAudit.lean').read_bytes(),'validated combined source')
    src=base+b'\n'+(H/EXT).read_bytes()+b'\n'+fixture_source()
    cap(len(src)<=r.MAX_FILE,'native source bytes')
    return src

def counts():
    return {'baseline_theorems':79,'baseline_examples':542,
            'new_theorem_candidates':len(THEOREMS),'new_examples':fixture_source().count(b'example : ')}
def audit_names(): return prior.audit_names()+['SeedLeanFormal.Naturality082.'+n for n in THEOREMS]+[SPEC,FIXTURES]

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
            need(set(ax)<=prior.AXIOMS and len(set(ax))==len(ax),'unapproved/repeated axiom')
            seen.append(n); amap[n]=ax
        elif msg in markers: seen.append(msg)
    need(seen==audit_names(),'missing, repeated, unexpected or misordered audit')
    hist=historical.read_pinned(historical.RECEIPT,historical.RECEIPT_SHA)
    need(len(hist['axioms'])==79 and all(set(amap[n])==set(a) for n,a in hist['axioms'].items()),'baseline axiom drift')
    return amap

def check():
    hist=historical.verify()
    src=source_bytes()
    return dict(version=nat.VERSION,counts=counts(),source_bytes=len(src),source_sha256=r.sha(src),
        historical_v081_evidence=hist,controls=fx.controls(),native_naturality_specification='UNVERIFIED',
        general_typed_substitution='UNPROVEN',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')

def native(exe='lean',timeout=420):
    cap(r.integer(timeout,1,420),'native timeout limit')
    exe=shutil.which(exe)
    if not exe: raise r.Abstain('Lean unavailable; native naturality UNVERIFIED')
    exe=str(Path(exe).absolute()); src=source_bytes()
    historical.verify()
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='seedlean082_native_') as td:
        try:
            rc,o,e=direct.process(exe,['--version'],min(30,timeout),td)
            v=o.decode('utf8','strict').strip()
            cap(rc==0 and v.startswith('Lean (version 4.36.0,'),'Lean 4.36.0 required')
            p=Path(td)/'NaturalityAudit.lean'; p.write_bytes(src)
            left=int(timeout-(time.monotonic()-start)); cap(left>=1,'native time exhausted')
            rc,o,e=direct.process(exe,[str(p)],left,td)
        except direct.Abstain as ex: raise r.Abstain(str(ex)) from ex
        amap=validate_native(rc,o,e)
    return dict(version=nat.VERSION,native_naturality_specification='ACCEPT',lean_version=v,
        counts=counts(),new_theorems=list(THEOREMS),axioms=amap,source_sha256=r.sha(src),source_bytes=len(src),
        stdout_sha256=r.sha(o),stderr_sha256=r.sha(e),stdout_utf8=o.decode('utf8'),stderr_utf8=e.decode('utf8'),
        elapsed_s=time.monotonic()-start,historical_v081_receipt_sha256=historical.RECEIPT_SHA,
        general_typed_substitution='UNPROVEN',python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')

def receipt_consistency(rec):
    src=source_bytes()
    need(rec['version']==nat.VERSION and rec['source_sha256']==r.sha(src) and rec['source_bytes']==len(src),'source identity')
    need(rec['historical_v081_receipt_sha256']==historical.RECEIPT_SHA,'historical binding')
    need(rec['lean_version'].startswith('Lean (version 4.36.0,') and rec['counts']==counts()
        and rec['new_theorems']==list(THEOREMS),'native metadata')
    need(type(rec['elapsed_s']) in (int,float) and math.isfinite(rec['elapsed_s']) and 0<rec['elapsed_s']<=420,'elapsed time')
    for k,v in [('native_naturality_specification','ACCEPT'),('general_typed_substitution','UNPROVEN'),
                ('python_implementation_soundness','UNPROVEN'),('external_meaning','UNVERIFIED')]:
        need(rec[k]==v,'status boundary')
    o,e=(rec[k+'_utf8'].encode('utf8') for k in ('stdout','stderr'))
    need(r.sha(o)==rec['stdout_sha256'] and r.sha(e)==rec['stderr_sha256'],'log hashes')
    amap=validate_native(0,o,e); need(amap==rec['axioms'],'axiom map')
    return dict(receipt_consistency='ACCEPT',historical_native_naturality_specification='ACCEPT',
        native_execution_repeated_here=False,receipt_is_cryptographic_attestation=False,
        total_axiom_audits=len(amap),sorryAx_dependent_theorems=0,axiom_free_theorems=sum(not a for a in amap.values()),
        counts=counts(),source_sha256=r.sha(src),general_typed_substitution='UNPROVEN',python_implementation_soundness='UNPROVEN')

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
            out=dict(source_bytes=len(src),source_sha256=r.sha(src),native_naturality_specification='UNVERIFIED')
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
