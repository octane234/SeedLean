#!/usr/bin/env python3
"""v0.8 exact dependent inference and refinement scope/transport audit.
Conversion search is deliberately absent from exact inference. NONE/ABSTAIN is
not a rejection by the full kernel. Frozen v0.7.2 verifier remains authoritative.
"""
import argparse
import collections
import json
import sqlite3
import sys
import tempfile
from contextlib import closing
from pathlib import Path
import seedlean as s
import seedlean_refine as r
import seedlean_refine_stream as stream
import seedlean_dag as dag
import reference_interop as oracle

VERSION = '0.8'
H = Path(__file__).resolve().parent
need, cap = r.need, r.cap
N, Z, S = ('c','Nat'), ('c','Nat.zero'), ('c','Nat.succ')
MAX_FUEL = r.MAX_DEPTH + 1
MAX_WORK = r.MAX_WORK

class Work:
    def __init__(self, limit=MAX_WORK):
        cap(r.integer(limit,1,MAX_WORK), 'dependent work contract')
        self.limit, self.used = limit, 0
    def tick(self, n=1):
        self.used += n
        cap(self.used <= self.limit, 'dependent work limit')

def scoped(t, ambient, work):
    """Independent direct traversal; charge every expanded node, not unique objects."""
    need(type(ambient) is int and ambient >= 0, 'invalid ambient depth')
    todo = [(t,ambient,1)]
    nodes = 0
    while todo:
        t,n,d = todo.pop()
        work.tick()
        nodes += 1
        cap(d <= r.MAX_DEPTH and nodes <= r.MAX_EXPANDED,'dependent term bounds')
        need(type(t) is tuple and bool(t) and type(t[0]) is str,'malformed term')
        k = t[0]
        if k in ('s','v'):
            need(len(t)==2 and r.integer(t[1],0,10000 if k=='s' else 9999),'invalid sort/index')
            if k=='v' and t[1]>=n:
                return False
        elif k=='c':
            need(len(t)==2 and type(t[1]) is str and len(t[1])<=256 and s.valid_name(t[1]),'invalid constant')
        elif k in ('a','p','l'):
            need(len(t)==3,'compound arity')
            todo.append((t[2],n+(k!='a'),d+1))
            todo.append((t[1],n,d+1))
        else:
            raise r.Failure('unknown term tag')
    return True

def context_scoped(g,work):
    need(type(g) is tuple,'context shape')
    cap(len(g)<=r.MAX_DEPTH,'dependent context limit')
    return all(scoped(a,len(g)-i-1,work) for i,a in enumerate(g))

def equal(a,b,work):
    todo=[(a,b)]
    while todo:
        x,y=todo.pop(); work.tick()
        if x[0]!=y[0]: return False
        if x[0] in ('a','p','l'):
            todo.extend(((x[1],y[1]),(x[2],y[2])))
        elif x!=y: return False
    return True

def lift(t,amount,cutoff,work,depth=1):
    work.tick(); cap(depth<=r.MAX_DEPTH,'lift depth')
    k=t[0]
    if k=='v': return ('v', t[1]+amount if cutoff<=t[1] else t[1])
    if k in ('s','c'): return t
    return (k,lift(t[1],amount,cutoff,work,depth+1),lift(t[2],amount,cutoff+(k!='a'),work,depth+1))

def subst(t,arg,cutoff,work,depth=1):
    work.tick(); cap(depth<=r.MAX_DEPTH,'substitution depth')
    k=t[0]
    if k=='v':
        if t[1]==cutoff: return lift(arg,cutoff,0,work)
        return ('v',t[1]-1) if t[1]>cutoff else t
    if k in ('s','c'): return t
    return (k,subst(t[1],arg,cutoff,work,depth+1),subst(t[2],arg,cutoff+(k!='a'),work,depth+1))

def primitive_type(name):
    if name=='Nat': return ('s',1)
    if name=='Nat.zero': return N
    if name=='Nat.succ': return ('p',N,N)
    m=s.REC_NAME.fullmatch(name)
    if not m: return None
    u=int(m[1])
    motive=('p',N,('s',u))
    base=('a',('v',0),Z)
    step=('p',N,('p',('a',('v',2),('v',0)),('a',('v',3),('a',S,('v',1)))))
    result=('p',N,('a',('v',3),('v',0)))
    return ('p',motive,('p',base,('p',step,result)))

def global_type(env,name):
    p=primitive_type(name)
    if p is not None: return p
    if s.reserved_primitive(name): return None
    return env[name].typ if name in env else None

def _infer(env,g,t,fuel,work):
    """Mirror inferExact's successful rules; path fuel plus separate Python work.
    Inputs validated by exact_type or exact_declaration. None is fragment failure."""
    work.tick()
    if fuel==0: return None
    tag=t[0]
    if tag=='s': a=('s',t[1]+1)
    elif tag=='v':
        if t[1]>=len(g): return None
        a=lift(g[t[1]],t[1]+1,0,work)
    elif tag=='c':
        a=global_type(env,t[1])
        if a is None: return None
    elif tag in ('p','l'):
        left=_infer(env,g,t[1],fuel-1,work)
        if left is None or left[0]!='s': return None
        cap(len(g)<r.MAX_DEPTH,'dependent context limit')
        right=_infer(env,(t[1],)+g,t[2],fuel-1,work)
        if right is None: return None
        if tag=='p':
            if right[0]!='s': return None
            a=('s',0 if right[1]==0 else max(left[1],right[1]))
        else: a=('p',t[1],right)
    else:
        f=_infer(env,g,t[1],fuel-1,work)
        if f is None or f[0]!='p': return None
        xt=_infer(env,g,t[2],fuel-1,work)
        if xt is None or not equal(xt,f[1],work): return None
        a=subst(f[2],t[2],0,work)
    # Conservative executable resource/scope contract, not a proof that all types inhabit a sort.
    need(scoped(a,len(g),work),'exact result outside scope')
    return a

def exact_type(env,g,t,fuel=MAX_FUEL,work=None):
    """For diagnostics: assumes globals already admitted. Open context is scoped,
    not necessarily well typed. Only exact_verify publishes closed admissions."""
    if work is None: work=Work()
    cap(r.integer(fuel,0,MAX_FUEL),'fuel contract')
    need(context_scoped(g,work) and scoped(t,len(g),work),'exact input scope')
    return _infer(env,g,t,fuel,work)

def exact_declaration(env,n,d,fuel,work):
    need(type(n) is str and s.valid_name(n) and not s.reserved_primitive(n) and n not in env,'invalid/fresh declaration')
    need(type(d) is s.Decl and d.kind in ('def','theorem'),'declaration kind')
    st=exact_type(env,(),d.typ,fuel,work)
    if st is None or st[0]!='s' or (d.kind=='theorem' and st!=('s',0)): return False
    v=exact_type(env,(),d.value,fuel,work)
    return v is not None and equal(v,d.typ,work)

def exact_verify(parent,targets=(),fuel=MAX_FUEL,limit=MAX_WORK,dual=True):
    """Transactional: expose no accepted prefix on fragment abstention."""
    work=Work(limit); cap(r.integer(fuel,0,MAX_FUEL),'fuel contract')
    entries=r.selected(parent,targets); env={}
    k=s.Kernel(); o=oracle.Oracle()
    for n,d in entries:
        if not exact_declaration(env,n,d,fuel,work):
            raise r.Abstain('outside exact dependent fragment at '+n+'; use refinement replay')
        if dual:
            k.add(n,d); o.add(n,d)
        env[n]=d
    if not dual: k.env=env
    fps={n:s.statement_digest(k,n) for n,d in entries if d.kind=='theorem'}
    return {'version':VERSION,'exact_fragment':'ACCEPT','dual_check':dual,
            'admission_status':'DUAL_ACCEPT' if dual else 'UNVERIFIED',
            'parent_sha256':r.sha(parent),'selected_sha256':r.sha(dag.encode(env)),
            'declarations':len(env),'theorems':len(fps),'fingerprints':fps,
            'fuel':fuel,'logical_work':work.used,'kernel_work':k.total_steps if dual else None,
            'oracle_work':o.steps if dual else None,
            'formal_exact_checker':'UNVERIFIED','python_implementation_soundness':'UNPROVEN',
            'external_meaning':'UNVERIFIED'}

def scope_audit_index(parent,idx,targets,work):
    """Post-replay independent scope and selected rule checks.
    Does not establish rule validity by itself. No untyped conversion scope claim.
    Prefix dictionaries contain only completed prior groups. No cross-prefix cache.
    """
    prefix={}; counts=collections.Counter()
    max_ctx=0
    for j,(n,d) in enumerate(r.selected(parent,targets)):
        data,count=idx.group(j)
        need(data[0]==n,'scope audit declaration binding')
        need(scoped(d.typ,0,work) and scoped(d.value,0,work),'closed declaration')
        with closing(idx.records(j)) as rows:
            for i,(rule,gi,ai,bi,ps,args),last in rows:
                work.tick()
                a,b=idx.get(ai),idx.get(bi)
                if rule=='delta':
                    need(a[0]=='c' and a[1] in prefix and equal(prefix[a[1]].value,b,work),'delta prefix audit')
                    counts['delta_prefix']+=1
                if rule not in r.TYPING:
                    counts['untyped_non_judgment']+=1
                    continue
                g=tuple(idx.get(k) for k in gi); max_ctx=max(max_ctx,len(g))
                need(context_scoped(g,work),'tail-relative context scope')
                need(scoped(a,len(g),work) and scoped(b,len(g),work),'subject or result scope')
                counts['typing_judgments']+=1
                counts['context_entries']+=len(g)
                if rule=='var':
                    need(a[0]=='v' and a[1]<len(g),'variable index')
                    expect=lift(g[a[1]],a[1]+1,0,work)
                    need(equal(expect,b,work),'independent variable lifting')
                    counts['variable_lift']+=1
                elif rule=='const':
                    want=global_type(prefix,a[1])
                    need(want is not None and scoped(want,0,work) and equal(want,b,work),'global type or prefix mismatch')
                    counts['constant_prefix']+=1
                elif rule=='app':
                    # Retrieve exact local, earlier function premise; no global sharing.
                    need(ps[0]<i,'forward premise in audit')
                    tid=idx.one('SELECT tid FROM occurrences WHERE g=? AND i=?',(j,ps[0]))[0]
                    prule,pg,pa,pb,_,_=idx.row(tid)
                    ft=idx.get(pb)
                    need(prule in r.TYPING and pg==gi and equal(idx.get(pa),a[1],work) and ft[0]=='p','function premise binding')
                    need(equal(subst(ft[2],a[2],0,work),b,work),'independent dependent substitution')
                    counts['application_substitution']+=1
        prefix[n]=d
        counts['closed_declarations']+=1
    return {'counts':dict(counts),'maximum_context_entries':max_ctx,'scope_audit_work':work.used}

def verify(parent,path,targets=(),limit=MAX_WORK,audit_limit=MAX_WORK,capacity=32,cache=64,page_kib=128,disk_bytes=stream.MAX_DISK,dual=True):
    with tempfile.TemporaryDirectory(prefix='seedlean080_') as td:
        idx=stream.open_index(path,Path(td)/'proof.db',cache,page_kib,disk_bytes)
        try:
            result=stream.replay_index(parent,idx,targets,limit,capacity,dual)
            audit=scope_audit_index(parent,idx,targets,Work(audit_limit))
        finally:
            idx.close()
    return {'version':VERSION,'refinement':result,'dependent_scope_audit':'ACCEPT',**audit,
            'dependent_specification':'UNVERIFIED','python_implementation_soundness':'UNPROVEN',
            'untyped_conversion_scope_preservation':'NOT_CLAIMED','external_meaning':'UNVERIFIED'}

def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('--version',action='version',version=VERSION); sub=ap.add_subparsers(dest='command',required=True)
    for name in ('exact','verify'):
        q=sub.add_parser(name); q.add_argument('certificate'); q.add_argument('--target',action='append',default=[]); q.add_argument('--work',type=int,default=MAX_WORK); q.add_argument('--replay-only',action='store_true')
        if name=='exact': q.add_argument('--fuel',type=int,default=MAX_FUEL)
        else:
            q.add_argument('trace'); q.add_argument('--audit-work',type=int,default=MAX_WORK); q.add_argument('--premise-cache',type=int,default=32); q.add_argument('--term-cache',type=int,default=64); q.add_argument('--page-kib',type=int,default=128); q.add_argument('--max-disk-bytes',type=int,default=stream.MAX_DISK)
    a=ap.parse_args(argv)
    try:
        parent=r.read(a.certificate)
        if a.command=='exact': out=exact_verify(parent,a.target,a.fuel,a.work,not a.replay_only)
        else: out=verify(parent,a.trace,a.target,a.work,a.audit_work,a.premise_cache,a.term_cache,a.page_kib,a.max_disk_bytes,not a.replay_only)
        print(json.dumps(out,sort_keys=True)); return 0
    except (r.Abstain,MemoryError,RecursionError) as e: print('ABSTAIN:',e); return 2
    except sqlite3.Error as e:
        if getattr(e,'sqlite_errorcode',None) in (sqlite3.SQLITE_FULL,sqlite3.SQLITE_NOMEM):
            print('ABSTAIN: SQLite resource contract',e); return 2
        print('REJECT:',e); return 1
    except s.Reject as e:
        if 'budget exhausted' in str(e): print('ABSTAIN:',e); return 2
        print('REJECT:',e); return 1
    except (r.Failure,ValueError,OSError,IndexError,KeyError,TypeError) as e:
        print('REJECT:',e); return 1
if __name__=='__main__':
    for f in (sys.stdout,sys.stderr):
        if hasattr(f,'reconfigure'): f.reconfigure(encoding='utf8',errors='backslashreplace')
    sys.exit(main())
