#!/usr/bin/env python3
"""SeedLean 0.7.1: explicit derivations for the restricted formal model.
The producer is untrusted. Replay validates each local rule, not the producer.
No change to the frozen kernel. Native formal replay is a separate status.
"""
import argparse, hashlib, json, os, re, shutil, sys, tempfile, time, zlib
from pathlib import Path
import seedlean as s, seedlean_dag as dag, reference_interop as oracle
import formal_model as model, formal_audit as fa, seedlean_direct as direct
HERE=Path(__file__).resolve().parent
VERSION='0.7.1'; MAGIC=b'SLR\x01'; MAX_RAW=32*1024*1024; MAX_FILE=8*1024*1024
MAX_ROWS=150000; MAX_TERMS=50000; MAX_DEPTH=100; MAX_EXPANDED=200000; MAX_WORK=3000000
class Failure(Exception): pass
class Abstain(Exception): pass
def need(p,msg='invalid trace rule'):
    if not p: raise Failure(msg)
def cap(p,msg='trace resource budget'):
    if not p: raise Abstain(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def canonical(obj): return json.dumps(obj,separators=(',',':'),sort_keys=True,ensure_ascii=True).encode('ascii')
def integer(x,lo=0,hi=MAX_WORK): return type(x) is int and lo<=x<=hi
def exact_keys(o,keys): need(type(o) is dict and set(o)==set(keys),'unexpected fields')
def contract():
    """Exact executable/specification identities, not a claim of formal equivalence."""
    names=('seedlean.py','seedlean_dag.py','formal_model.py','reference_interop.py','seedlean_refine.py','SeedLeanFormal_v2.lean','SeedLean07_FormalAudit_v2.lean')
    return {'profile':'seedlean-refinement-local-derivations-v1','files':{n:sha((HERE/n).read_bytes()) for n in names},'nat_profile_sha256':sha(s.NAT_PROFILE.encode('ascii')),'universal_refinement':'UNPROVEN'}
def no_duplicates(pairs):
    out={}
    for k,v in pairs:
        need(k not in out,'duplicate JSON key'); out[k]=v
    return out

def encode(o):
    raw=canonical(o); cap(len(raw)<=MAX_RAW,'uncompressed trace bytes'); blob=MAGIC+zlib.compress(raw,9)
    cap(len(blob)+32<=MAX_FILE,'compressed trace bytes'); return blob+hashlib.sha256(blob).digest()
def decode(blob):
    cap(len(blob)<=MAX_FILE,'compressed trace bytes'); need(len(blob)>36 and blob[:4]==MAGIC,'trace header')
    need(hashlib.sha256(blob[:-32]).digest()==blob[-32:],'trace checksum')
    try:
        dec=zlib.decompressobj(); raw=dec.decompress(blob[4:-32],MAX_RAW+1)
        cap(len(raw)<=MAX_RAW,'uncompressed trace bytes'); need(dec.eof and not dec.unused_data and not dec.unconsumed_tail,'truncated or trailing compressed trace')
        o=json.loads(raw,object_pairs_hook=no_duplicates,parse_constant=lambda x: (_ for _ in ()).throw(Failure('invalid JSON constant')))
    except (zlib.error, UnicodeError, ValueError) as e: raise Failure('invalid trace encoding') from e
    need(canonical(o)==raw,'noncanonical trace JSON'); return o

def read(path,limit=MAX_FILE):
    with open(path,'rb') as f: b=f.read(limit+1)
    cap(len(b)<=limit,'input byte limit'); return b

def selected(parent,targets):
    # Full parent is structurally decoded; only the selected closure is admitted.
    entries,_=dag.decode(parent); env=dict(entries); seen=set(); todo=list(targets) if targets else list(env)
    while todo:
        n=todo.pop(); need(n in env,'unknown target or dependency')
        if n in seen: continue
        seen.add(n); d=env[n]
        todo.extend(x for x in s.dependencies(d.typ)|s.dependencies(d.value) if not s.primitive(x))
    return [(n,d) for n,d in entries if n in seen]

class Pool:
    def __init__(self): self.rows=[]; self.ids={}; self.sizes=[]; self.depths=[]
    def term(self,t):
        if t in self.ids: return self.ids[t]
        k=t[0]
        if k in ('p','l','a'):
            a,b=self.term(t[1]),self.term(t[2]); row=[k,a,b]; size=1+self.sizes[a]+self.sizes[b]; depth=1+max(self.depths[a],self.depths[b])
        else: row=list(t); size=depth=1
        cap(len(self.rows)<MAX_TERMS and size<=MAX_EXPANDED and depth<=MAX_DEPTH,'term dictionary bounds')
        i=len(self.rows); self.rows.append(row); self.ids[t]=i; self.sizes.append(size); self.depths.append(depth); return i

class Producer:
    def __init__(self,pool,env,limit=MAX_WORK):
        self.pool=pool; self.env=env; self.rows=[]; self.memo={}; self.imemo={}; self.wmemo={}; self.budget=s.Budget(limit); self.limit=limit
    def tick(self):
        try: self.budget.tick()
        except s.Reject as e: raise Abstain(str(e)) from e
    def emit(self,rule,g,a,b,ps=(),args=()):
        self.tick(); row=[rule,[self.pool.term(t) for t in g],self.pool.term(a),self.pool.term(b),list(ps),list(args)]
        key=canonical(row)
        if key not in self.memo:
            cap(len(self.rows)<MAX_ROWS,'proof row limit'); self.memo[key]=len(self.rows); self.rows.append(row)
        return self.memo[key]
    def op_lift(self,t,a,c,n):
        out=s.shift(t,a,c,self.budget); return out,self.emit('lift',(),t,out,args=(a,c,n))
    def op_subst(self,b,x,n,d=0):
        out=s.instantiate(b,x,self.budget,d); return out,self.emit('subst',(),b,out,args=(self.pool.term(x),n,d))
    def refl(self,t): return self.emit('refl',(),t,t)
    def trans(self,a,b,c,p,q):
        if a==b: return q
        if b==c: return p
        return self.emit('trans',(),a,c,(p,q))
    def symm(self,a,b,p): return p if a==b else self.emit('symm',(),b,a,(p,))
    def whnf(self,t):
        self.tick()
        if t in self.wmemo: return self.wmemo[t]
        k=t[0]; out=t; p=self.refl(t)
        if k=='c' and not s.primitive(t[1]):
            need(t[1] in self.env,'unknown constant'); v=self.env[t[1]].value
            q=self.emit('delta',(),t,v); out,r=self.whnf(v); p=self.trans(t,v,out,q,r)
        elif k=='a':
            f,pf=self.whnf(t[1]); mid=('a',f,t[2]); q=self.emit('cong',(),t,mid,(pf,self.refl(t[2]))) if t!=mid else p
            if f[0]=='l':
                n=max(model.need_depth(f),model.need_depth(t[2])); v,op=self.op_subst(f[2],t[2],n)
                r=self.emit('beta',(),mid,v,(op,)); out,h=self.whnf(v); p=self.trans(t,mid,out,q,self.trans(mid,v,out,r,h))
            else:
                rec=s.recursor_args(mid)
                if rec is None: out,p=mid,q
                else:
                    rc,m,z,st,x=rec; nx,px=self.whnf(x); mid2=('a',f,nx)
                    r=self.emit('cong',(),mid,mid2,(self.refl(f),px)) if mid!=mid2 else self.refl(mid)
                    q=self.trans(t,mid,mid2,q,r)
                    if nx==('c','Nat.zero'): v=z; rule='iota0'
                    elif nx[0]=='a' and nx[1]==('c','Nat.succ'):
                        pred=nx[2]; v=('a',('a',st,pred),('a',f,pred)); rule='iotaS'
                    else: v=None
                    if v is None: out,p=mid2,q
                    else:
                        r=self.emit(rule,(),mid2,v); out,h=self.whnf(v); p=self.trans(t,mid2,out,q,self.trans(mid2,v,out,r,h))
        self.wmemo[t]=(out,p); return out,p
    def equal(self,a,b):
        self.tick()
        if a==b: return self.refl(a)
        x,p=self.whnf(a); y,q=self.whnf(b)
        if x==y: r=self.refl(x)
        else:
            need(x[0]==y[0] and x[0] in ('p','l','a'),'conversion unavailable')
            r=self.emit('cong',(),x,y,(self.equal(x[1],y[1]),self.equal(x[2],y[2])))
        return self.trans(a,x,b,p,self.trans(x,y,b,r,self.symm(b,y,q)))
    def sortproof(self,t,g):
        ty,p=self.infer(t,g); a,_=self.whnf(ty); need(a[0]=='s','not a type')
        if ty!=a:
            eq=self.equal(ty,a); z=self.emit('sort',g,a,('s',a[1]+1)); p=self.emit('coerce',g,t,a,(p,eq,z))
        return a[1],p
    def coerce(self,t,g,actual,p,expected):
        if actual==expected: return p
        q=self.equal(actual,expected); _,r=self.sortproof(expected,g)
        return self.emit('coerce',g,t,expected,(p,q,r))
    def infer(self,t,g=()):
        self.tick(); key=(t,g)
        if key in self.imemo: return self.imemo[key]
        k=t[0]; ps=(); rule=k
        if k=='s': a=('s',t[1]+1); rule='sort'
        elif k=='v':
            i=t[1]; need(0<=i<len(g),'unbound variable'); a,q=self.op_lift(g[i],i+1,0,len(g)-i-1); ps=(q,); rule='var'
        elif k=='c':
            a=s.primitive_type(t[1]) if s.primitive(t[1]) else self.env[t[1]].typ; rule='const'
        elif k=='p':
            u,p=self.sortproof(t[1],g); v,q=self.sortproof(t[2],(t[1],)+g); a=('s',0 if v==0 else max(u,v)); ps=(p,q); rule='pi'
        elif k=='l':
            _,p=self.sortproof(t[1],g); b,q=self.infer(t[2],(t[1],)+g); a=('p',t[1],b); ps=(p,q); rule='lam'
        else:
            f,p=self.infer(t[1],g); ft,_=self.whnf(f); need(ft[0]=='p','nonfunction'); p=self.coerce(t[1],g,f,p,ft)
            x,q=self.infer(t[2],g); q=self.coerce(t[2],g,x,q,ft[1]); a,r=self.op_subst(ft[2],t[2],len(g)); ps=(p,q,r); rule='app'
        out=(a,self.emit(rule,g,t,a,ps)); self.imemo[key]=out; return out
    def decl(self,d):
        u,p=self.sortproof(d.typ,()); need(d.kind!='theorem' or u==0,'not a proposition'); a,q=self.infer(d.value); q=self.coerce(d.value,(),a,q,d.typ)
        # Both existing kernels are checked at the declaration boundary by generate().
        return p,q

def generate(parent,targets=(),limit=MAX_WORK,prune=True):
    cap(integer(limit,1,MAX_WORK),'invalid work limit'); entries=selected(parent,targets); pool=Pool(); env={}; groups=[]; k=s.Kernel(); o=oracle.Oracle(); work=0
    for n,d in entries:
        k.add(n,d); o.add(n,d)
        b=Producer(pool,env,max(1,limit-work)); roots=b.decl(d); work+=b.budget.used; cap(work<=limit,'generation work limit')
        groups.append([n,d.kind,pool.term(d.typ),pool.term(d.value),list(roots),b.rows]); env[n]=d
    trace={'version':VERSION,'contract':contract(),'parent_sha256':sha(parent),'selected_sha256':sha(dag.encode(env)),'targets':list(targets),'terms':pool.rows,'groups':groups}
    return compact(trace) if prune else trace

TYPING={'sort','var','const','pi','lam','app','coerce'}
CONVERSION={'refl','symm','trans','beta','delta','iota0','iotaS','cong'}
OPERATIONS={'lift','subst'}
ARITIES={'sort':(0,0),'var':(1,0),'const':(0,0),'pi':(2,0),'lam':(2,0),'app':(3,0),'coerce':(3,0),'refl':(0,0),'symm':(1,0),'trans':(2,0),'beta':(1,0),'delta':(0,0),'iota0':(0,0),'iotaS':(0,0),'cong':(2,0),'lift':(0,3),'subst':(0,3)}
class Terms:
    def __init__(self,rows):
        need(type(rows) is list and bool(rows),'empty term table'); cap(len(rows)<=MAX_TERMS,'term table limit')
        self.t=[]; self.sizes=[]; self.depth=[]; self.ambient=[]; seen=set(); total=0
        for i,row in enumerate(rows):
            need(type(row) is list and len(row) in (2,3) and type(row[0]) is str,'term row shape'); k=row[0]
            if k in ('s','v'):
                need(len(row)==2 and integer(row[1],0,10000 if k=='s' else 9999),'sort or index'); t=tuple(row); size=depth=1; ambient=0 if k=='s' else row[1]+1
            elif k=='c':
                need(len(row)==2 and type(row[1]) is str and len(row[1])<=256 and s.valid_name(row[1]),'invalid name'); t=tuple(row); size=depth=1; ambient=0
            elif k in ('p','l','a'):
                need(len(row)==3 and all(integer(x,0,i-1) for x in row[1:]),'forward or cyclic term index'); a,b=row[1:]; size=1+self.sizes[a]+self.sizes[b]; depth=1+max(self.depth[a],self.depth[b]); ambient=max(self.ambient[a],max(0,self.ambient[b]-(k!='a'))); t=(k,self.t[a],self.t[b])
            else: raise Failure('unknown term tag')
            cap(size<=MAX_EXPANDED and depth<=MAX_DEPTH,'term expansion bounds'); total+=size; cap(total<=MAX_WORK*10,'aggregate dictionary expansion')
            key=tuple(row); need(key not in seen,'duplicate term row'); seen.add(key); self.t.append(t); self.sizes.append(size); self.depth.append(depth); self.ambient.append(ambient)
    def get(self,i):
        need(integer(i,0,len(self.t)-1),'term index'); return self.t[i]

class Replay:
    def __init__(self,terms,env,limit=MAX_WORK):
        self.ts=terms; self.env=env; self.rows=[]; self.work=0; self.limit=limit; self.primitive=oracle.Oracle(); self.scope_cache={}
    def tick(self,n=1):
        self.work+=n; cap(self.work<=self.limit,'replay work limit')
    def scoped(self,t,n):
        # Independent bottom-up depth analysis; cached only for syntactic depth.
        if t not in self.scope_cache:
            self.scope_cache[t]=model.need_depth(t)
        return self.scope_cache[t]<=n
    def record(self,row):
        self.tick(); need(type(row) is list and len(row)==6,'proof row shape'); rule,gi,ai,bi,pi,args=row
        need(type(rule) is str and rule in ARITIES,'unknown rule'); need(type(gi) is list and type(pi) is list and type(args) is list,'proof vectors'); cap(len(gi)<=MAX_DEPTH,'context limit')
        need((len(pi),len(args))==ARITIES[rule],'premise or parameter arity'); need(all(integer(i,0,len(self.rows)-1) for i in pi),'forward or cyclic proof reference'); g=tuple(self.ts.get(i) for i in gi); a,b=self.ts.get(ai),self.ts.get(bi); ps=[self.rows[i] for i in pi]
        self.tick(self.ts.sizes[ai]+self.ts.sizes[bi]+sum(self.ts.sizes[i] for i in gi))
        if rule in TYPING:
            need(all(self.scoped(t,len(g)-j-1) for j,t in enumerate(g)) and self.scoped(a,len(g)) and self.scoped(b,len(g)),'typing scope')
            kind='type'
        else: need(not g,'unexpected context'); kind='conv' if rule in CONVERSION else 'op'
        def ty(p,ctx,t,out=None):
            need(p[0]=='type' and p[1]==ctx and p[2]==t and (out is None or p[3]==out),'typing premise mismatch'); return p[3]
        def conv(p,x,y): need(p[:4]==('conv',(),x,y),'conversion premise mismatch')
        def sortof(p,ctx,t):
            v=ty(p,ctx,t); need(v[0]=='s','sort premise'); return v[1]
        def operation(p,which,x,y,params): need(p==('op',(),x,y,which,tuple(params)),'operation premise mismatch')
        if rule=='sort': need(a[0]=='s' and b==('s',a[1]+1))
        elif rule=='var':
            need(a[0]=='v' and a[1]<len(g)); i=a[1]; operation(ps[0],'lift',g[i],b,(i+1,0,len(g)-i-1))
        elif rule=='const':
            need(a[0]=='c'); n=a[1]
            expected=self.primitive.primitive_type(n) if s.primitive(n) else self.env[n].typ if n in self.env else None
            need(b==expected,'constant not in admitted prefix or type mismatch')
        elif rule=='pi':
            need(a[0]=='p'); u=sortof(ps[0],g,a[1]); v=sortof(ps[1],(a[1],)+g,a[2]); need(b==('s',0 if v==0 else max(u,v)))
        elif rule=='lam':
            need(a[0]=='l'); sortof(ps[0],g,a[1]); t=ty(ps[1],(a[1],)+g,a[2]); need(b==('p',a[1],t))
        elif rule=='app':
            need(a[0]=='a'); f=ty(ps[0],g,a[1]); need(f[0]=='p'); ty(ps[1],g,a[2],f[1]); operation(ps[2],'subst',f[2],b,(a[2],len(g),0))
        elif rule=='coerce':
            old=ty(ps[0],g,a); conv(ps[1],old,b); sortof(ps[2],g,b)
        elif rule=='refl': need(a==b)
        elif rule=='symm': conv(ps[0],b,a)
        elif rule=='trans':
            middle=ps[0][3]; conv(ps[0],a,middle); conv(ps[1],middle,b)
        elif rule=='cong':
            need(a[0]==b[0] and a[0] in ('p','l','a')); conv(ps[0],a[1],b[1]); conv(ps[1],a[2],b[2])
        elif rule=='delta': need(a[0]=='c' and a[1] in self.env and self.env[a[1]].value==b,'delta outside admitted prefix or changed body')
        elif rule=='beta':
            need(a[0]=='a' and a[1][0]=='l'); f,x=a[1:]; n=max(model.need_depth(f),model.need_depth(x)); operation(ps[0],'subst',f[2],b,(x,n,0))
        elif rule in ('iota0','iotaS'):
            # Independent application-spine decomposition, no kernel whnf/recursor_args.
            spine=[]; h=a
            while h[0]=='a': spine.append(h[2]); h=h[1]
            need(len(spine)==4 and h[0]=='c' and s.REC_NAME.fullmatch(h[1]),'recursor spine'); x,st,z,m=spine
            if rule=='iota0': need(x==('c','Nat.zero') and b==z)
            else:
                need(x[0]=='a' and x[1]==('c','Nat.succ')); pred=x[2]; need(b==('a',('a',st,pred),('a',a[1],pred)))
        elif rule=='lift':
            amt,c,n=args; need(all(integer(i,0,10000) for i in args),'lift parameters'); need(self.scoped(a,n),'lift source scope'); self.tick(self.ts.sizes[ai]); need(model.named_lift(a,n,amt,c)==b and self.scoped(b,n+amt),'lift replay'); args=(amt,c,n)
        elif rule=='subst':
            x,n,d=args; arg=self.ts.get(x); need(integer(n,0,10000) and integer(d,0,MAX_DEPTH),'substitution parameters'); need(self.scoped(a,n+d+1) and self.scoped(arg,n),'substitution scope'); self.tick(self.ts.sizes[ai]+self.ts.sizes[x]); need(model.named_subst(a,arg,n,d)==b and self.scoped(b,n+d),'substitution replay'); args=(arg,n,d)
        self.rows.append((kind,g,a,b,rule,tuple(args)))
    def group(self,group,entry):
        need(type(group) is list and len(group)==6,'group shape'); n,kind,ti,vi,roots,rows=group; en,d=entry
        need(n==en and kind==d.kind and self.ts.get(ti)==d.typ and self.ts.get(vi)==d.value,'declaration binding mismatch')
        need(type(rows) is list and bool(rows),'empty derivation'); cap(len(rows)<=MAX_ROWS,'proof row limit'); need(type(roots) is list and len(roots)==2,'root shape')
        for row in rows: self.record(row)
        need(all(integer(i,0,len(self.rows)-1) for i in roots),'root index'); st,val=[self.rows[i] for i in roots]
        need(st[:3]==('type',(),d.typ) and st[3][0]=='s' and (kind!='theorem' or st[3]==('s',0)),'statement typing root'); need(val[:4]==('type',(),d.value,d.typ),'proof typing root'); need(s.valid_name(n) and not s.reserved_primitive(n) and n not in self.env,'declaration name')
        # Only after replaying every local rule and both roots is the declaration available.
        self.env[n]=d

def verify(parent,trace,targets=(),limit=MAX_WORK,dual=True):
    cap(integer(limit,1,MAX_WORK),'invalid work limit'); exact_keys(trace,['version','contract','parent_sha256','selected_sha256','targets','terms','groups']); need(trace['version']==VERSION and trace['parent_sha256']==sha(parent) and trace['targets']==list(targets),'trace request mismatch'); need(trace['contract']==contract(),'refinement contract mismatch')
    entries=selected(parent,targets); need(type(trace['groups']) is list and len(trace['groups'])==len(entries),'declaration coverage mismatch'); ts=Terms(trace['terms']); env={}; count=0; work=0; rules={}
    for group,entry in zip(trace['groups'],entries):
        r=Replay(ts,env,max(1,limit-work)); r.group(group,entry); work+=r.work; cap(work<=limit,'aggregate replay work'); count+=len(r.rows); cap(count<=MAX_ROWS,'aggregate row limit')
        for row in r.rows: rules[row[4]]=rules.get(row[4],0)+1
    cert=dag.encode(env); need(sha(cert)==trace['selected_sha256'],'selected certificate mismatch')
    k=s.Kernel(); o=oracle.Oracle()
    if dual:
        for n,d in entries: k.add(n,d); o.add(n,d)
    else: k.env=env
    fps={n:s.statement_digest(k,n) for n,d in entries if d.kind=='theorem'}
    return {'version':VERSION,'local_derivation_replay':'ACCEPT','native_formal_replay':'UNVERIFIED','python_implementation_soundness':'UNPROVEN','external_meaning':'UNVERIFIED','parent_sha256':sha(parent),'selected_sha256':sha(cert),'trace_sha256':sha(encode(trace)),'contract_sha256':sha(canonical(trace['contract'])),'declarations':len(entries),'theorems':len(fps),'fingerprints':fps,'rows':count,'unique_terms':len(ts.t),'replay_work':work,'rules':rules,'kernel_work':k.total_steps if dual else None,'oracle_work':o.steps if dual else None,'dual_check':dual}

def compact(trace):
    """Backward proof reachability, then backward term reachability; stable indices."""
    groups=[]; needed=set()
    for n,k,t,v,roots,rows in trace['groups']:
        live=set(); todo=roots[:]
        while todo:
            j=todo.pop()
            if j in live: continue
            live.add(j); todo.extend(rows[j][4])
        ids={old:new for new,old in enumerate(sorted(live))}; out=[]; needed.update((t,v))
        for j in sorted(live):
            rule,g,a,b,ps,args=rows[j]; out.append([rule,g,a,b,[ids[p] for p in ps],args]); needed.update(g); needed.update((a,b))
            if rule=='subst': needed.add(args[0])
        groups.append([n,k,t,v,[ids[i] for i in roots],out])
    todo=list(needed); table=trace['terms']
    while todo:
        i=todo.pop(); row=table[i]
        if row[0] in ('p','l','a'):
            for j in row[1:]:
                if j not in needed: needed.add(j); todo.append(j)
    ids={old:new for new,old in enumerate(sorted(needed))}; newtable=[]
    for i in sorted(needed):
        row=table[i]; newtable.append([row[0],ids[row[1]],ids[row[2]]] if row[0] in ('p','l','a') else row[:])
    out=[]
    for n,k,t,v,roots,rows in groups:
        rr=[]
        for rule,g,a,b,ps,args in rows:
            rr.append([rule,[ids[i] for i in g],ids[a],ids[b],ps,[ids[args[0]],*args[1:]] if rule=='subst' else args])
        out.append([n,k,ids[t],ids[v],roots,rr])
    return {**trace,'terms':newtable,'groups':out}

def formal_source(parent,trace,targets=(),limit=MAX_WORK):
    """Generate concrete Lean proofs of the model's typing and CheckedEnv judgments.
    This is not a formal proof of the Python producer or verifier algorithm.
    """
    verify(parent,trace,targets,limit,dual=False)
    ts=Terms(trace['terms']); ids={t:i for i,t in enumerate(ts.t)}
    T=lambda i:f'rt{i}'; tt=lambda t:T(ids[t]); q=lambda n:json.dumps(n,ensure_ascii=True)
    def const(n):
        if n in ('Nat','Nat.zero','Nat.succ'): return {'Nat':'.nat','Nat.zero':'.zero','Nat.succ':'.succ'}[n]
        if s.primitive(n): return f'(.natRec {n.rsplit(".",1)[1]})'
        return f'(.user {q(n)})'
    def ctx(g): return '['+', '.join(T(i) for i in g)+']'
    lines=['','namespace SeedLeanFormal','namespace Refinement071','set_option maxHeartbeats 8000000','set_option maxRecDepth 8192','set_option linter.unusedVariables false','']
    for i,row in enumerate(trace['terms']):
        k=row[0]
        if k in ('s','v'): v=f'.{"sort" if k=="s" else "var"} {row[1]}'
        elif k=='c': v=f'.cn {const(row[1])}'
        else: v=f'.{{}} {T(row[1])} {T(row[2])}'.format({'a':'app','p':'pi','l':'lam'}[k])
        lines.append(f'abbrev {T(i)} : Term := {v}')
    lines.extend(['abbrev re0 : Env := []','theorem checked0 : CheckedEnv re0 := CheckedEnv.empty'])
    env={}; decl_ids={}; audits=[]
    for j,(n,k,ti,vi,roots,rows) in enumerate(trace['groups']):
        e=f're{j}'; decl=f'rd{j}'; lines.append(f'abbrev {decl} : Decl := ⟨.{"thm" if k=="theorem" else "defn"}, {T(ti)}, {T(vi)}⟩')
        for i,(rule,gi,ai,bi,ps,args) in enumerate(rows):
            a,b=ts.get(ai),ts.get(bi); g=ctx(gi); A,B=T(ai),T(bi); hs=[f'rp{j}_{x}' for x in ps]; name=f'rp{j}_{i}'
            if rule in TYPING: typ=f'HasType {e} {g} {A} {B}'; pref='HasType.'
            elif rule in CONVERSION: typ=f'Conv {e} {A} {B}'; pref='Conv.'
            else: typ=''; pref=''
            # Explicit environment argument avoids accidental metavariable inference.
            E=f'(e := {e})'; p=' '.join(hs)
            if rule=='sort': body=f'{pref}sort {E} {g} {a[1]}'
            elif rule=='var': body=f'{pref}var {E} {g} {a[1]} {T(gi[a[1]])} (by first | rfl | decide)'
            elif rule=='const': body=f'{pref}cn {E} {g} {const(a[1])} {B} (by first | rfl | decide)'
            elif rule in ('pi','lam','app','coerce'):
                op='conv' if rule=='coerce' else rule; h=hs[:2] if rule=='app' else hs
                body=f'{pref}{op} {E} '+ ' '.join(h)
            elif rule=='refl': body=f'{pref}refl {E} {A}'
            elif rule in ('symm','trans'): body=f'{pref}{rule} {E} {p}'
            elif rule=='cong': body=f'{pref}{dict(a="app",p="pi",l="lam")[a[0]]} {E} {p}'
            elif rule=='delta': body=f'{pref}delta {E} {q(a[1])} rd{decl_ids[a[1]]} (by first | rfl | decide)'
            elif rule=='beta': body=f'{pref}beta {E} {tt(a[1][1])} {tt(a[1][2])} {tt(a[2])}'
            elif rule in ('iota0','iotaS'):
                rc,m,z,st,x=s.recursor_args(a); u=rc[1].rsplit('.',1)[1]; body=f'{pref}{"iotaZero" if rule=="iota0" else "iotaSucc"} {E} {u} {tt(m)} {tt(z)} {tt(st)}'+(f' {tt(x[2])}' if rule=='iotaS' else '')
            elif rule=='lift':
                amt,c,n0=args; typ=f'lift {amt} {c} {A} = {B}'; body='by first | rfl | decide'
            elif rule=='subst':
                x,n0,d=args; typ=f'subst {T(x)} {d} {A} = {B}'; body='by first | rfl | decide'
            else: raise Failure('unknown source rule')
            # Use explicit equality transport for the three rules whose result is
            # computed by substitution/lifting, so their certificates are consumed.
            if rule=='var': body=f'Eq.mp (congrArg (fun v => HasType {e} {g} {A} v) {hs[0]}) ({body})'
            elif rule=='app': body=f'Eq.mp (congrArg (fun v => HasType {e} {g} {A} v) {hs[2]}) ({body})'
            elif rule=='beta': body=f'Eq.mp (congrArg (fun v => Conv {e} {A} v) {hs[0]}) ({body})'
            lines.append(f'theorem {name} : {typ} := {body}')
        st,val=roots; root_st=f'rp{j}_{st}'; root_val=f'rp{j}_{val}'; u=ts.get(rows[st][3])[1]
        kindproof='fun _ => rfl' if u==0 else '(by intro h; cases h)'
        lines.append(f'theorem admitted{j} : Admissible {e} {q(n)} {decl} :=\n  ⟨(by first | rfl | decide), typing_term_scope {e} [] {T(ti)} (.sort {u}) {root_st},\n    typing_term_scope {e} [] {T(vi)} {T(ti)} {root_val},\n    ⟨{u}, {root_st}, {kindproof}⟩, {root_val}⟩')
        lines.append(f'abbrev re{j+1} : Env := ({q(n)}, {decl}) :: {e}')
        lines.append(f'theorem checked{j+1} : CheckedEnv re{j+1} := CheckedEnv.push (e := {e}) (n := {q(n)}) (d := {decl}) checked{j} admitted{j}')
        audits.append(f'admitted{j}'); decl_ids[n]=j
    lines.extend([f'theorem complete : CheckedEnv re{len(trace["groups"])} := checked{len(trace["groups"])}','end Refinement071','end SeedLeanFormal'])
    audits.append('complete')
    lines.extend(f'#print axioms SeedLeanFormal.Refinement071.{name}' for name in audits)
    lines.extend(['#eval IO.println "SEEDLEAN071_REFINEMENT_COMPLETE"',''])
    # Includes the exact Windows-validated full v2 audit; original file frozen.
    src=(HERE/'SeedLean07_FormalAudit_v2.lean').read_bytes()+('\n'.join(lines)).encode('utf8'); cap(len(src)<=MAX_FILE,'Lean source budget'); return src,audits

def compare_operations(parent,trace,targets=(),limit=MAX_WORK):
    """Finite differential correspondence with actual frozen kernel operations.
    This is deliberately distinct from independent rule replay and universal refinement.
    """
    verify(parent,trace,targets,limit,dual=False)
    ts=Terms(trace['terms']); entries=selected(parent,targets); k=s.Kernel(); counts={}; work=0
    for group,(n,d) in zip(trace['groups'],entries):
        for rule,gi,ai,bi,ps,args in group[-1]:
            g=tuple(ts.get(i) for i in gi); a,b=ts.get(ai),ts.get(bi); k.budget=s.Budget(min(500000,max(1,limit-work)))
            if rule in TYPING:
                if rule=='coerce': k.check(a,b,g)
                else: need(k.infer(a,g)==b,'frozen inference mismatch')
                cat='typing'
            elif rule in CONVERSION: need(k.equal(a,b),'frozen conversion mismatch'); cat='conversion'
            elif rule=='lift': need(s.shift(a,args[0],args[1],k.budget)==b,'frozen lift mismatch'); cat='lift'
            else: need(s.instantiate(a,ts.get(args[0]),k.budget,args[2])==b,'frozen substitution mismatch'); cat='subst'
            counts[cat]=counts.get(cat,0)+1; work+=k.budget.used; cap(work<=limit,'differential work limit')
        k.add(n,d)
    return {'finite_operation_correspondence':'ACCEPT','counts':counts,'work':work,'universal_python_refinement':'UNPROVEN'}

MARKER='SEEDLEAN071_REFINEMENT_COMPLETE'
def native_log(rc,out,err,audits):
    text=(out+b'\n'+err).decode('utf8','replace')
    cap(len(out)+len(err)<=4*1024*1024,'native log limit')
    if rc!=0 and re.search('heartbeat|recursion depth|out of memory|timeout',text,re.I): raise Abstain('native resources exhausted: '+text[:12000])
    need(rc==0 and not re.search(r'(?:^|:\s*)(?:error|warning):',text,re.M|re.I),'native diagnostics:\n'+text[:16000]); need('sorryAx' not in text,'sorryAx')
    seen=[]; amap={}
    for line in text.splitlines():
        msg=line.split(': info: ',1)[-1].strip().removeprefix('info: ')
        ma=re.fullmatch(r"'(SeedLeanFormal\.[A-Za-z0-9_.]+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",msg)
        if ma:
            name=ma[1]; ax=[] if ma[3] is None else [x.strip() for x in ma[3].split(',')]; need(set(ax)<={'propext','Classical.choice','Quot.sound'},'unexpected axiom'); seen.append(name); amap[name]=ax
        elif msg in ('SEEDLEAN07_FORMAL_SPEC_COMPLETE','SEEDLEAN07_FORMAL_FIXTURES_COMPLETE',MARKER): seen.append(msg)
    expected=['SeedLeanFormal.'+n for n in fa.THEOREMS]+['SEEDLEAN07_FORMAL_SPEC_COMPLETE','SEEDLEAN07_FORMAL_FIXTURES_COMPLETE']+['SeedLeanFormal.Refinement071.'+n for n in audits]+[MARKER]
    need(seen==expected,'incomplete, duplicate or misordered native audit'); return amap

def native(parent,trace,targets=(),timeout=420,exe='lean',limit=MAX_WORK):
    cap(integer(timeout,1,3600),'timeout contract'); src,audits=formal_source(parent,trace,targets,limit); exe=shutil.which(exe)
    if not exe: raise Abstain('Lean unavailable; native refinement UNVERIFIED')
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='seedlean071_') as td:
        try:
            rc,o,e=direct.process(exe,['--version'],timeout,td); version=o.decode('utf8','replace').strip(); cap(rc==0 and version.startswith('Lean (version 4.36.0,'),'Lean 4.36.0 required')
            p=Path(td)/'RefinementAudit.lean'; p.write_bytes(src); rc,o,e=direct.process(exe,[str(p)],timeout,td)
        except direct.Abstain as ex: raise Abstain(str(ex)) from ex
    amap=native_log(rc,o,e,audits)
    return {'native_formal_replay':'ACCEPT','lean_version':version,'source_sha256':sha(src),'trace_sha256':sha(encode(trace)),'contract_sha256':sha(canonical(trace['contract'])),'selected_sha256':trace['selected_sha256'],'axioms':amap,'stdout_sha256':sha(o),'stderr_sha256':sha(e),'elapsed_s':time.monotonic()-start,'python_implementation_soundness':'UNPROVEN','external_meaning':'UNVERIFIED'}

def main(argv=None):
    for stream in (sys.stdout,sys.stderr):
        if hasattr(stream,'reconfigure'): stream.reconfigure(encoding='utf8',errors='backslashreplace')
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION); sub=p.add_subparsers(dest='mode',required=True)
    for name in ('trace','verify','lean-source','native','compare'):
        a=sub.add_parser(name); a.add_argument('certificate'); a.add_argument('--target',action='append',default=[]); a.add_argument('--work',type=int,default=MAX_WORK)
        if name!='trace': a.add_argument('trace')
        if name in ('trace','lean-source'): a.add_argument('-o',required=True)
        if name=='verify': a.add_argument('--replay-only',action='store_true')
        if name=='native': a.add_argument('--timeout',type=int,default=420); a.add_argument('--lean-exe',default='lean'); a.add_argument('--receipt')
    a=p.parse_args(argv)
    try:
        parent=read(a.certificate); targets=a.target
        if a.mode=='trace':
            need(not Path(a.o).exists(),'output exists'); tr=generate(parent,targets,a.work); out=verify(parent,tr,targets,a.work); dag.atomic_write(a.o,encode(tr)); out['trace_bytes']=len(encode(tr))
        else:
            tr=decode(read(a.trace))
            if a.mode=='verify': out=verify(parent,tr,targets,a.work,not a.replay_only)
            elif a.mode=='compare': out=compare_operations(parent,tr,targets,a.work)
            elif a.mode=='lean-source':
                need(not Path(a.o).exists(),'output exists'); src,audits=formal_source(parent,tr,targets,a.work); dag.atomic_write(a.o,src); out={'source_bytes':len(src),'source_sha256':sha(src),'audit_theorems':len(audits),'native_formal_replay':'UNVERIFIED'}
            else:
                if a.receipt: need(not Path(a.receipt).exists(),'receipt exists')
                out=native(parent,tr,targets,a.timeout,a.lean_exe,a.work)
                if a.receipt: dag.atomic_write(a.receipt,canonical(out)+b'\n')
        print(json.dumps(out,sort_keys=True)); return 0
    except (Abstain,RecursionError,MemoryError) as e: print('ABSTAIN:',e); return 2
    except s.Reject as e:
        if 'budget exhausted' in str(e): print('ABSTAIN:',e); return 2
        print('REJECT:',e); return 1
    except (Failure,ValueError,OSError,KeyError,IndexError,TypeError,model.ModelError) as e: print('REJECT:',e); return 1
if __name__=='__main__': sys.exit(main())
