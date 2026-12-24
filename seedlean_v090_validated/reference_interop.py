"""Independent bounded NbE reference checker for the shared SeedLean fragment.
Not Lean and not formally verified. Uses semantic closures and de Bruijn levels,
not SeedLean substitution, conversion or inference. Fixture oracle only.
"""
from dataclasses import dataclass
import seedlean as s

@dataclass
class Closure:
    body: tuple
    env: tuple
class Oracle:
    def __init__(self,limit=3_000_000): self.limit=limit; self.globals={}; self.types={}; self.steps=0
    def tick(self):
        self.steps+=1
        if self.steps>self.limit: raise s.Reject('oracle budget exhausted')
    def apply_cl(self,c,a): return self.eval(c.body,(a,)+c.env)
    def apply(self,f,a):
        self.tick()
        if f[0]=='l': return self.apply_cl(f[2],a)
        if f[0]=='rec' and len(f[2])<4:
            args=f[2]+(a,)
            if len(args)<4: return ('rec',f[1],args)
            p,z,step,n=args
            if n==('c','Nat.zero'): return z
            if n[0]=='a' and n[1]==('c','Nat.succ'):
                prev=n[2]; rec=self.apply(('rec',f[1],args[:3]),prev)
                return self.apply(self.apply(step,prev),rec)
            return ('rec',f[1],args)
        return ('a',f,a)
    def eval(self,t,env=()):
        self.tick(); k=t[0]
        if k=='v': return env[t[1]]
        if k=='s': return t
        if k=='c':
            n=t[1]
            if n.startswith('Nat.rec.'): return ('rec',n,())
            if n in ('Nat','Nat.zero','Nat.succ'): return t
            return self.globals[n]
        if k in ('l','p'): return (k,self.eval(t[1],env),Closure(t[2],env))
        return self.apply(self.eval(t[1],env),self.eval(t[2],env))
    def quote(self,v,depth):
        self.tick(); k=v[0]
        if k=='free': return ('v',depth-1-v[1])
        if k in ('s','c'): return v
        if k=='rec':
            out=('c',v[1])
            for a in v[2]: out=('a',out,self.quote(a,depth))
            return out
        if k=='a': return ('a',self.quote(v[1],depth),self.quote(v[2],depth))
        return (k,self.quote(v[1],depth),self.quote(self.apply_cl(v[2],('free',depth)),depth+1))
    def check(self,t,expected,ctx,env):
        if self.quote(self.infer(t,ctx,env),len(ctx))!=self.quote(expected,len(ctx)):
            raise s.Reject('oracle type mismatch')
    def sort_of(self,t,ctx,env):
        v=self.infer(t,ctx,env)
        if v[0]!='s': raise s.Reject('oracle expected sort')
        return v[1]
    def primitive_type(self,n):
        # Independently written de Bruijn terms, not the inherited primitive_type.
        N=('c','Nat'); Z=('c','Nat.zero'); S=('c','Nat.succ'); P=lambda a,b:('p',a,b); A=lambda f,x:('a',f,x); V=lambda i:('v',i)
        if n=='Nat': return ('s',1)
        if n=='Nat.zero': return N
        if n=='Nat.succ': return P(N,N)
        u=int(n.split('.')[-1]); motive=P(N,('s',u)); base=A(V(0),Z)
        step=P(N,P(A(V(2),V(0)),A(V(3),A(S,V(1)))))
        return P(motive,P(base,P(step,P(N,A(V(3),V(0))))))
    def infer(self,t,ctx=(),env=()):
        self.tick(); k=t[0]
        if k=='s': return ('s',t[1]+1)
        if k=='v': return ctx[t[1]]
        if k=='c':
            n=t[1]
            if n in ('Nat','Nat.zero','Nat.succ') or n.startswith('Nat.rec.'): return self.eval(self.primitive_type(n))
            return self.types[n]
        if k=='p':
            u=self.sort_of(t[1],ctx,env); dom=self.eval(t[1],env)
            v=self.sort_of(t[2],(dom,)+ctx,(('free',len(ctx)),)+env)
            return ('s',0 if v==0 else max(u,v))
        if k=='l':
            self.sort_of(t[1],ctx,env); dom=self.eval(t[1],env); d=len(ctx)
            body=self.infer(t[2],(dom,)+ctx,(('free',d),)+env)
            # Reify inferred body type into a closure over original lexical context.
            return ('p',dom,Closure(self.quote(body,d+1),env))
        ft=self.infer(t[1],ctx,env)
        if ft[0]!='p': raise s.Reject('oracle application of nonfunction')
        self.check(t[2],ft[1],ctx,env)
        return self.apply_cl(ft[2],self.eval(t[2],env))
    def validate(self,t,depth=0):
        self.tick()
        if type(t) is not tuple or not t: raise s.Reject('oracle malformed term')
        tag=t[0]
        if tag in ('s','v'):
            if len(t)!=2 or type(t[1]) is not int or t[1]<0 or (tag=='v' and t[1]>=depth): raise s.Reject('oracle invalid index/sort')
        elif tag=='c':
            if len(t)!=2 or type(t[1]) is not str: raise s.Reject('oracle invalid constant')
        elif tag in ('p','l','a'):
            if len(t)!=3: raise s.Reject('oracle malformed compound')
            self.validate(t[1],depth); self.validate(t[2],depth+(tag in ('p','l')))
        else: raise s.Reject('oracle unsupported term')
    def add(self,n,d):
        if d.kind not in ('def','theorem'): raise s.Reject('oracle unsupported declaration')
        self.validate(d.typ); self.validate(d.value)
        if n in self.globals: raise s.Reject('oracle duplicate declaration')
        lev=self.sort_of(d.typ,(),())
        if d.kind=='theorem' and lev!=0: raise s.Reject('oracle non-proposition theorem')
        typ=self.eval(d.typ); self.check(d.value,typ,(),())
        self.types[n]=typ; self.globals[n]=self.eval(d.value)
    def check_entries(self,entries):
        for n,d in entries: self.add(n,d)
        return self.steps
