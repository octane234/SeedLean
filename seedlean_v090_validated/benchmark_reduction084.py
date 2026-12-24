"""Deterministic syntax-trace retention comparison and end-to-end typed replay."""
import argparse,json,platform,hashlib
import benchmark_refine as measure
import seedlean_reduction as red
import seedlean_refine as r
import seedlean_context as c
import seedlean_dependent as d
from dependent_fixtures import N,Z,V,APP,LAM
SCALES=(8,24,48)
def request(n):
    t=Z
    for _ in range(n):t=APP(LAM(N,V(0)),t)
    return dict(version=red.VERSION,context=(),term=t,type=N,paths=((),)*n)
def syntax_stage(q,retain=False):
    w=d.Work();t=q['term'];a=q['type'];history=[]
    digest,s=c.output_digest(t,a,w);chain=hashlib.sha256(b'SeedLean084-beta-chain-v1\0'+bytes.fromhex(digest))
    if retain:history.append(t)
    for p in q['paths']:
        y=red.beta(t,p,0,w);red.replay_pair(t,y,p,0,w);digest,s=c.output_digest(y,a,w)
        chain.update(r.canonical(p));chain.update(bytes.fromhex(digest));t=y
        if retain:history.append(t)
    return dict(result_sha256=digest,chain_sha256=chain.hexdigest(),logical_work=w.used,steps=len(q['paths']),result_bytes=s,
        snapshots_retained=len(history),final_term=t)
def run(n,reps):
    q=request(n);data=r.canonical(q)
    stream=syntax_stage(q);retained=syntax_stage(q,True)
    assert all(stream[k]==retained[k] for k in stream if k!='snapshots_retained')
    full=red.verify(data);compact=red.verify(data,compact=True)
    assert full['chain_sha256']==stream['chain_sha256'] and full['result_sha256']==stream['result_sha256']
    assert all(full[k]==v for k,v in compact.items())
    return dict(input_bytes=len(data),full_report_bytes=len(r.canonical(full)),compact_report_bytes=len(r.canonical(compact)),
                syntax_stream=stream,syntax_retained=retained,
                typed={k:full[k] for k in ('result_sha256','chain_sha256','logical_work','kernel_work','oracle_work','steps')},
                stages={m:measure.measure(f,reps) for m,f in [('syntax_stream',lambda:syntax_stage(q)),('syntax_retained',lambda:syntax_stage(q,True)),('typed_compact',lambda:red.verify(data,compact=True))]})
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repeats',type=int,default=3);a=p.parse_args()
    if not 1<=a.repeats<=5:p.error('repeats 1..5')
    print(json.dumps(dict(version=red.VERSION,platform=platform.platform(),python=platform.python_version(),repeats=a.repeats,
        native='UNMEASURED',method='Separate untraced timing and tracemalloc trials. Prebuilt inputs excluded. Syntax stages verify both paths and hash all endpoints; retained stores every term snapshot until return, stream stores only current/next plus redex replay. Typed stage includes exact synthesis and independent kernel/oracle checking. No hard RSS bound; no universal performance claim.',
        fixtures={str(n):run(n,a.repeats) for n in SCALES}),sort_keys=True,indent=2))
if __name__=='__main__':main()
