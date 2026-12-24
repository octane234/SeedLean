#!/usr/bin/env python3
"""Bounded, primitive-only beta common-reduct witness verification.
Reject means invalid witness, never a decision of nonconvertibility.
"""
import argparse, hashlib, json, sys
from pathlib import Path
import seedlean_refine as r
import seedlean_context as c
import seedlean_dependent as d
import seedlean_reduction as red
import formal_model as named
VERSION='0.8.6'
MAX_STEPS=64
need,cap=r.need,r.cap

def parse(data,w):
    cap(len(data)<=c.MAX_INPUT,'input bytes')
    x=json.loads(data,object_pairs_hook=r.no_duplicates,parse_constant=lambda _:(_ for _ in ()).throw(r.Failure('nonfinite JSON')))
    r.exact_keys(x,('version','ambient','left','right','left_paths','right_paths'))
    need(x['version']==VERSION and r.integer(x['ambient'],0,256),'version/ambient')
    for k in ('left_paths','right_paths'):
        need(type(x[k]) is list,'paths')
        cap(len(x[k])<=MAX_STEPS,'branch step count')
        for p in x[k]:
            need(type(p) is list and all(type(i) is int and i in (0,1) for i in p),'path entries')
            cap(len(p)<=r.MAX_DEPTH,'path depth')
    return {**x,'left':c.freeze(x['left'],w),'right':c.freeze(x['right'],w)}

def trace(t,paths,n,w,chain):
    need(d.scoped(t,n,w),'initial scope')
    for p in paths:
        y=red.beta(t,p,n,w)
        red.replay_pair(t,y,p,n,w)
        chain.update(r.canonical(p));chain.update(bytes.fromhex(r.sha(r.canonical(y))))
        t=y
    return t

def verify(data,limit=c.MAX_WORK,compact=False):
    w=d.Work(limit);o=parse(data,w);n=o['ambient'];a,b=o['left'],o['right']
    chain=hashlib.sha256(b'SeedLean086-join-v1\0'+bytes.fromhex(r.sha(r.canonical(o))))
    try:
        chain.update(b'L');l=trace(a,o['left_paths'],n,w,chain)
        chain.update(b'R');q=trace(b,o['right_paths'],n,w,chain)
        need(d.equal(l,q,w),'branches do not reach same term; no conclusion about convertibility')
        pi=a[0]==b[0]=='p'
        projected=None
        if pi:
            need(l[0]=='p','Pi head disappeared')
            projected=[]
            for i in (0,1):
                paths=[[p[1:] for p in o[k] if p and p[0]==i] for k in ('left_paths','right_paths')]
                need(all(p for k in ('left_paths','right_paths') for p in o[k]),'invalid root Pi path')
                u=trace(a[i+1],paths[0],n+i,w,hashlib.sha256(b'project-left'))
                v=trace(b[i+1],paths[1],n+i,w,hashlib.sha256(b'project-right'))
                need(d.equal(u,v,w) and d.equal(u,l[i+1],w),'component replay disagreement')
                projected.append({'left_paths':paths[0],'right_paths':paths[1],
                                  'common_sha256':r.sha(r.canonical(u))})
    except named.ModelError as ex:raise r.Failure('independent named replay failed') from ex
    out=dict(version=VERSION,syntax_certificate='DUAL_ACCEPT',mode='beta_only',
             ambient=n,steps=len(o['left_paths'])+len(o['right_paths']),
             input_sha256=r.sha(r.canonical(o)),witness_sha256=chain.hexdigest(),
             common_sha256=r.sha(r.canonical(l)),common_bytes=len(r.canonical(l)),
             pi_projection='DUAL_ACCEPT' if pi else 'NOT_APPLICABLE',
             logical_work=w.used,native_rigidity_specification='NATIVE_PENDING',
             raw_confluence='UNPROVEN',pi_injectivity='UNPROVEN',
             python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
    if not compact:out.update(common=l,components=projected)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('request');p.add_argument('--compact',action='store_true');p.add_argument('--work',type=int,default=c.MAX_WORK);a=p.parse_args()
    try:print(json.dumps(verify(r.read(Path(a.request),c.MAX_INPUT),a.work,a.compact),sort_keys=True));return 0
    except (r.Abstain,MemoryError,RecursionError) as ex:print('ABSTAIN:',ex);return 2
    except (r.Failure,ValueError,TypeError,OSError) as ex:print('REJECT:',ex);return 1
if __name__=='__main__':sys.exit(main())
