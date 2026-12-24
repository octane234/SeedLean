#!/usr/bin/env python3
"""Path-directed beta certificates: exact synthesis plus two endpoint checkers.
Primitive-only, no universal subject-reduction or implementation-refinement claim.
"""
import argparse,hashlib,json,sys
from pathlib import Path
import seedlean_refine as r
import seedlean_dependent as d
import seedlean_context as c
import seedlean as kernel
import formal_model as named
VERSION='0.8.4'
need,cap=r.need,r.cap
MAX_STEPS=64
def parse(data,w):
    cap(len(data)<=c.MAX_INPUT,'input bytes')
    try:
        x=json.loads(data,object_pairs_hook=r.no_duplicates,
            parse_constant=lambda _:(_ for _ in ()).throw(r.Failure('nonfinite JSON')))
    except (ValueError,UnicodeError) as e:raise r.Failure('invalid JSON') from e
    r.exact_keys(x,('version','context','term','type','paths'));need(x['version']==VERSION,'version')
    need(type(x['context']) is list and type(x['paths']) is list,'context/paths shape')
    cap(len(x['context'])<=c.MAX_CONTEXT,'context limit')
    cap(1<=len(x['paths'])<=MAX_STEPS,'step count')
    for p in x['paths']:
        need(type(p) is list and all(type(i) is int and i in (0,1) for i in p),'path entries must be 0 or 1')
        cap(len(p)<=r.MAX_DEPTH,'path depth')
    return dict(version=VERSION,context=tuple(c.freeze(a,w) for a in x['context']),
                term=c.freeze(x['term'],w),type=c.freeze(x['type'],w),paths=tuple(tuple(p) for p in x['paths']))

def size_and_uses(t,w,uses=False):
    todo=[(t,0,1)];count=hits=0
    while todo:
        x,b,dep=todo.pop();w.tick();count+=1
        cap(count<=r.MAX_EXPANDED and dep<=r.MAX_DEPTH,'expanded input limits')
        if x[0]=='v' and uses and x[1]==b:hits+=1
        if x[0] in ('a','p','l'):
            todo.extend(((x[1],b,dep+1),(x[2],b+(x[0]!='a'),dep+1)))
    return count,hits

def beta(t,path,n,w):
    trail=[];node=t;ambient=n
    for i in path:
        w.tick();need(node[0] in ('a','p','l'),'path enters atom')
        trail.append((node,i));ambient+=int(i==1 and node[0]!='a');node=node[i+1]
    need(node[0]=='a' and node[1][0]=='l','selected position is not beta redex')
    b,x=node[1][2],node[2]
    need(d.scoped(b,ambient+1,w) and d.scoped(x,ambient,w),'redex scope')
    bs,uses=size_and_uses(b,w,True);xs,_=size_and_uses(x,w)
    cap(bs+uses*(xs-1)<=r.MAX_EXPANDED,'substitution expansion')
    y=d.subst(b,x,0,w)
    need(d.scoped(y,ambient,w),'contractum scope')
    for form,i in reversed(trail):
        y=(form[0],y,form[2]) if i==0 else (form[0],form[1],y)
    need(d.scoped(y,n,w),'output term scope/expansion')
    return y

def replay_pair(before,after,path,n,w):
    # Independent path traversal: every off-path subtree must be unchanged.
    # Only the selected redex is reconstructed in the named oracle.
    for i in path:
        w.tick();need(before[0]==after[0] and before[0] in ('a','p','l'),'context constructor changed')
        need(d.equal(before[2-i],after[2-i],w),'off-path subtree changed')
        n+=int(i==1 and before[0]!='a')
        before,after=before[i+1],after[i+1]
    need(before[0]=='a' and before[1][0]=='l','replay redex missing')
    b,x=before[1][2],before[2]
    # Charge named traversal including expanded output; bounded by direct preflight.
    bs,uses=size_and_uses(b,w,True);xs,_=size_and_uses(x,w)
    cap(bs+uses*(xs-1)<=r.MAX_EXPANDED,'named expansion')
    w.tick(bs+xs+bs+uses*(xs-1))
    expected=named.named_subst(b,x,n,0)
    need(d.equal(expected,after,w),'named beta disagreement')

def verify(data,limit=c.MAX_WORK,compact=False):
    w=d.Work(limit);dual=c.Dual(limit);o=parse(data,w);g,t,a,paths=(o[k] for k in ('context','term','type','paths'))
    try:
        need(d.context_scoped(g,w) and d.scoped(t,len(g),w) and d.scoped(a,len(g),w),'scope')
        for i,b in enumerate(g):c.formed(g[i+1:],b,w)
        sem=dual.context(g);c.formed(g,a,w);dual.form(g,sem,a)
        c.exact_at(g,t,a,w);dual.at(g,sem,t,a)
        digest,initial_bytes=c.output_digest(t,a,w)
        chain=hashlib.sha256(b'SeedLean084-beta-chain-v1\0'+bytes.fromhex(digest))
        exact_equal=0;conversion_needed=0;max_pair_bytes=initial_bytes
        for p in paths:
            out=beta(t,p,len(g),w);replay_pair(t,out,p,len(g),w)
            inferred=d.exact_type({},g,out,work=w)
            if inferred is None:raise r.Abstain('target exact synthesis outside fragment')
            c.formed(g,inferred,w);dual.form(g,sem,inferred)
            # Two normalizing checkers independently validate both the synthesized
            # type and the original claimed type. A conversion-only target is allowed.
            dual.at(g,sem,out,inferred);dual.at(g,sem,out,a)
            if d.equal(inferred,a,w):exact_equal+=1
            else:conversion_needed+=1
            digest,nb=c.output_digest(out,a,w);max_pair_bytes=max(max_pair_bytes,nb)
            chain.update(r.canonical(p));chain.update(bytes.fromhex(digest));t=out
        final_digest,final_bytes=c.output_digest(t,a,w)
    except kernel.Reject as e:
        if 'budget' in str(e).lower():raise r.Abstain('independent checker budget') from e
        raise r.Failure('endpoint checker rejected: '+str(e)) from e
    except named.ModelError as e:raise r.Failure('named scope disagreement') from e
    out=dict(version=VERSION,certificate='DUAL_ACCEPT',syntax_replay='NAMED_ACCEPT',
        input_sha256=r.sha(r.canonical(o)),result_sha256=final_digest,result_bytes=final_bytes,
        chain_sha256=chain.hexdigest(),steps=len(paths),exact_type_steps=exact_equal,
        conversion_needed_steps=conversion_needed,max_pair_bytes=max_pair_bytes,
        logical_work=w.used,kernel_work=dual.k.budget.used,oracle_work=dual.o.steps,
        formal_reduction_specification='NATIVE_PENDING',general_raw_subject_reduction='UNPROVEN',
        python_implementation_soundness='UNPROVEN',external_meaning='UNVERIFIED')
    if not compact:out.update(term=t,type=a)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('request');p.add_argument('--work',type=int,default=c.MAX_WORK);p.add_argument('--compact',action='store_true')
    a=p.parse_args()
    try:print(json.dumps(verify(r.read(Path(a.request),c.MAX_INPUT),a.work,a.compact),sort_keys=True));return 0
    except (r.Abstain,MemoryError,RecursionError) as e:print('ABSTAIN:',e);return 2
    except (r.Failure,OSError,ValueError,TypeError) as e:print('REJECT:',e);return 1
if __name__=='__main__':sys.exit(main())
