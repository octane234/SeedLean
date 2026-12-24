#!/usr/bin/env python3
"""SeedLean 0.5: bounded, untrusted semantic elaboration and replay receipts."""
import argparse, hashlib, json, re, sys, os, tempfile, shutil
from dataclasses import dataclass, asdict
from pathlib import Path
import seedlean as s
import seedlean_dag as dag
import seedlean_meta as meta
VERSION='0.5.0'
PROFILE='seedlean-surface-v1'
class Abstain(Exception): pass
class Stale(Exception): pass
class Ambiguous(s.Reject): pass
@dataclass(frozen=True)
class Limits:
    max_bytes:int=1_000_000
    max_tokens:int=100_000
    max_decls:int=4096
    max_depth:int=96
    max_numeral:int=64
    steps:int=500_000
    max_total_work:int=30_000_000
    max_candidates:int=128
    max_trials:int=2048
    max_implicit:int=4
    max_receipt_bytes:int=16_000_000

def require(ok,msg):
    if not ok: raise s.Reject(msg)
def bound(ok,msg):
    if not ok: raise Abstain(msg)
def digest(b): return hashlib.sha256(b).hexdigest()
def canonical(x): return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()
def objhash(x): return digest(canonical(x))
def implementation_hashes():
    here=Path(__file__).resolve().parent
    return {n:digest((here/n).read_bytes()) for n in ('seedlean_elab.py','seedlean.py','seedlean_dag.py','seedlean_meta.py','seedlean_stream.py')}
def read_bounded(path,n):
    with open(path,'rb') as f: b=f.read(n+1)
    bound(len(b)<=n,'input bytes'); return b

def parse_json(raw):
    def pairs(xs):
        out={}
        for k,v in xs:
            require(k not in out,'duplicate JSON key: '+k); out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=pairs)

def scope_normalize(scope):
    if scope is None: scope={}
    require(type(scope) is dict and set(scope)<= {'label','candidates','obligations'},'invalid scope fields')
    label=scope.get('label','default'); candidates=scope.get('candidates',[]); obligations=scope.get('obligations',[])
    require(type(label) is str and len(label)<=256,'invalid scope label')
    for seq in (candidates,obligations):
        require(type(seq) is list and all(type(x) is str and 0<len(x)<=1024 for x in seq),'invalid scope list')
        bound(len(seq)<=128,'scope list limit'); require(len(set(seq))==len(seq),'duplicate scope entry')
    require(all(x in ('Prop','Type') or ident(x) for x in candidates),'invalid scope candidate')
    return {'label':label,'candidates':sorted(candidates),'obligations':sorted(obligations)}

LEX=re.compile(r'\s+|--[^\r\n]*|:=|=>|->|→|∀|λ|[(){}:,;@]|[0-9]+|[A-Za-z_][A-Za-z0-9_.]*')
ID=re.compile(r'[A-Za-z_][A-Za-z0-9_.]*\Z')
KEYS={'def','theorem','Prop','Type','Sort','forall','fun','by','intro','exact','assumption','rfl','sorry','admit','axiom','Pi','lam','import','apply'}
def ident(x): return bool(ID.fullmatch(x)) and x not in KEYS
class Parser:
    def __init__(self,text,lim):
        self.text=text; self.lim=lim; self.ts=[]; p=0; self.i=0; self.depth=0
        while p<len(text):
            m=LEX.match(text,p); require(m is not None,f'invalid source character at offset {p}')
            t=m.group(); p=m.end()
            if not t.isspace() and not t.startswith('--'):
                self.ts.append(({'→':'->','∀':'forall','λ':'fun'}.get(t,t),m.start(),p))
                bound(len(self.ts)<=lim.max_tokens,'token limit')
    def peek(self): return self.ts[self.i][0] if self.i<len(self.ts) else ''
    def take(self,t=None):
        v=self.peek(); require(bool(v) and (t is None or t==v),f'expected {t or "token"}, found {v or "end of input"} at token {self.i}')
        self.i+=1; return v
    def name(self):
        x=self.take(); require(ident(x),'expected identifier: '+x); return x
    def binder(self,implicit=False):
        a=self.take(); require(a=='(' or (implicit and a=='{'),'expected typed binder')
        n=self.name(); self.take(':'); ty=self.expr(); self.take(')' if a=='(' else '}'); return n,ty,a=='{'
    def expr(self):
        self.depth+=1; bound(self.depth<=self.lim.max_depth,'syntax depth')
        try:
            if self.peek() in ('fun','forall'):
                tag=self.take(); bs=[self.binder()]
                while self.peek()=='(': bs.append(self.binder())
                self.take('=>' if tag=='fun' else ','); body=self.expr()
                for n,ty,_ in reversed(bs): body=(tag,n,ty,body)
                return body
            a=self.application()
            if self.peek()=='->': self.take(); return ('arrow',a,self.expr())
            return a
        finally: self.depth-=1
    def atom_start(self,t): return bool(t) and (t in ('(','@','Prop','Type','Sort') or t.isdigit() or ident(t))
    def application(self):
        a=self.atom(); args=[]
        while self.atom_start(self.peek()): args.append(self.atom())
        return ('app',a,tuple(args)) if args else a
    def atom(self):
        t=self.take()
        if t=='(':
            a=self.expr(); self.take(')'); return a
        if t=='@': return ('explicit',self.name())
        if t in ('Prop','Type'): return ('sort',int(t=='Type'))
        if t=='Sort':
            v=self.take(); require(v.isdigit() and len(v)<=4,'Sort level must be 0..9999'); return ('sort',int(v))
        if t.isdigit():
            bound(len(t)<=len(str(self.lim.max_numeral)) and int(t)<=self.lim.max_numeral,'numeral limit'); return ('num',int(t))
        require(ident(t),'unexpected expression token: '+t); return ('name',t)
    def tactics(self):
        self.take('by'); out=[]
        while self.peek() not in ('','def','theorem'):
            t=self.take()
            if t=='intro':
                names=[self.name()]
                while ident(self.peek()): names.append(self.name())
                out.extend(('intro',n) for n in names)
            elif t=='exact': out.append(('exact',self.expr()))
            elif t in ('assumption','rfl'): out.append((t,))
            else: raise s.Reject('unsupported tactic: '+t)
            if self.peek()==';': self.take()
        require(bool(out),'empty tactic block'); return ('by',tuple(out))
    def declarations(self):
        count=0
        while self.peek():
            start=self.ts[self.i][1]; kind=self.take(); require(kind in ('def','theorem'),'expected def/theorem')
            name=self.name(); bs=[]; explicit=False
            while self.peek() in ('(','{'):
                b=self.binder(True); require(not (explicit and b[2]),'implicit binders must precede explicit binders'); explicit|=not b[2]; bs.append(b)
                bound(len(bs)<=self.lim.max_depth,'binder limit')
            self.take(':'); ty=self.expr(); self.take(':='); val=self.tactics() if self.peek()=='by' else self.expr()
            end=self.ts[self.i-1][2]; count+=1; bound(count<=self.lim.max_decls,'declaration limit')
            yield kind,name,bs,ty,val,start,end
        require(count>0,'empty source')

# All inference below is advisory. Kernel.add independently checks the result.
def resource_error(exc): return 'resource budget exhausted' in str(exc) or 'limit exceeded' in str(exc)
def safe_try(fn):
    try: return fn()
    except s.Reject as e:
        if resource_error(e): raise Abstain(str(e)) from e
        return None

def occurs(t,depth=0):
    if t[0]=='v': return t[1]==depth
    if t[0] in ('s','c'): return False
    return occurs(t[1],depth) or occurs(t[2],depth+(t[0] in ('p','l')))

def spine(t):
    args=[]
    while t[0]=='a': args.append(t[2]); t=t[1]
    return t,list(reversed(args))
class Elaborator:
    def __init__(self,lim,scope):
        self.lim=lim; self.scope=scope; self.k=s.Kernel(lim.steps); self.signatures={}; self.events=[]; self.trials=0; self.total=0
    def lookup(self,n,names):
        if n in names: return s.var(names.index(n))
        require(n in self.k.env or s.primitive(n),'unknown identifier: '+n); return s.const(n)
    def expect(self,t,goal,ctx):
        if goal is not None: self.k.check(t,goal,ctx)
        return t
    def scope_terms(self):
        for n in self.scope['candidates']:
            if n=='Prop': yield s.sort(0)
            elif n=='Type': yield s.sort(1)
            elif n in self.k.env or s.primitive(n): yield s.const(n)
    def candidates(self,ctx,goal,actual):
        seen=set(); out=[]
        def visit(t):
            if t is None or t in seen: return
            seen.add(t); out.append(t); bound(len(out)<=self.lim.max_candidates,'candidate limit')
            if t[0]=='a': visit(t[1]); visit(t[2])
            elif t[0] in ('p','l'): visit(t[1]) # domain is in current context, body is not
        visit(goal)
        for i in range(len(ctx)):
            v=s.var(i); visit(v); visit(self.k.infer(v,ctx))
        for t in actual: visit(t); visit(self.k.infer(t,ctx))
        for t in self.scope_terms(): visit(t)
        return out
    def trial(self):
        self.trials+=1; bound(self.trials<=self.lim.max_trials,'implicit/tactic trial limit')
    def implicit(self,head,n,args,names,ctx,goal):
        arity=self.signatures[n]; bound(arity<=self.lim.max_implicit,'implicit binder limit')
        require(bool(args) or goal is not None,'implicit application needs arguments or expected type; use @')
        # Explicit argument types must be independently inferable in this restricted fragment.
        actual=[self.elab(a,names,ctx) for a in args]
        pool=self.candidates(ctx,goal,actual); winners=[]
        def walk(t,ty,left,choices):
            if not left:
                def finish():
                    q=t; qt=ty
                    for a in actual:
                        ft=self.k.whnf(qt); require(ft[0]=='p','too many arguments'); self.k.check(a,ft[1],ctx)
                        q=s.app(q,a); qt=s.instantiate(ft[2],a,self.k.budget)
                    if goal is not None: self.k.check(q,goal,ctx)
                    return q
                self.trial(); q=safe_try(finish)
                if q is not None:
                    winners.append((q,choices))
                    if len(winners)>1: raise Ambiguous('multiple implicit solutions in current candidate scope: '+n)
                return
            ft=self.k.whnf(ty); require(ft[0]=='p','invalid implicit signature')
            require(occurs(ft[2]),'unconstrained implicit binder; use @')
            for a in pool:
                self.trial()
                def advance():
                    self.k.check(a,ft[1],ctx); return s.instantiate(ft[2],a,self.k.budget)
                nt=safe_try(advance)
                if nt is not None: walk(s.app(t,a),nt,left-1,choices+[a])
        walk(head,self.k.infer(head,ctx),arity,[])
        require(bool(winners),'no implicit solution in current candidate scope: '+n+'; use @ for explicit arguments')
        q,choices=winners[0]; self.events.append({'rule':'implicit','name':n,'arguments':choices,'candidate_count':len(pool),'scope':'finite syntactic candidates only'}); return q
    def elab(self,a,names=(),ctx=(),goal=None):
        self.k.budget.tick(); tag=a[0]
        if tag in ('app','name','explicit'):
            h,args=(a[1],a[2]) if tag=='app' else (a,())
            if h[0]=='name' and h[1] not in names and self.signatures.get(h[1],0):
                return self.implicit(self.lookup(h[1],names),h[1],args,names,ctx,goal)
            if h[0] in ('name','explicit'): t=self.lookup(h[1],names)
            else: t=self.elab(h,names,ctx)
            for arg in args:
                ft=self.k.whnf(self.k.infer(t,ctx)); require(ft[0]=='p','application of non-function')
                t=s.app(t,self.elab(arg,names,ctx,ft[1]))
        elif tag=='sort': t=s.sort(a[1])
        elif tag=='num':
            t=s.const('Nat.zero')
            for _ in range(a[1]): self.k.budget.tick(); t=s.app(s.const('Nat.succ'),t)
        elif tag in ('forall','fun','arrow'):
            n,dom,body=(None,a[1],a[2]) if tag=='arrow' else a[1:]
            ty=self.elab(dom,names,ctx); self.k.sort_of(ty,ctx); subgoal=None
            if tag=='fun' and goal is not None:
                ft=self.k.whnf(goal); require(ft[0]=='p' and self.k.equal(ty,ft[1]),'lambda binder does not match goal'); subgoal=ft[2]
            b=self.elab(body,(n,)+names,(ty,)+ctx,subgoal)
            t=(('l' if tag=='fun' else 'p'),ty,b)
        else: raise s.Reject('unsupported expression')
        return self.expect(t,goal,ctx)
    def tactics(self,ts,goal,names,ctx):
        require(bool(ts),'unfinished tactic proof'); self.k.budget.tick(); t=ts[0]
        if t[0]=='intro':
            ft=self.k.whnf(goal); require(ft[0]=='p','intro requires function goal')
            self.events.append({'rule':'intro','name':t[1],'domain':ft[1]})
            return s.lam(ft[1],self.tactics(ts[1:],ft[2],(t[1],)+names,(ft[1],)+ctx))
        require(len(ts)==1,'tactics after solved goal')
        if t[0]=='exact': q=self.elab(t[1],names,ctx,goal)
        elif t[0]=='assumption':
            found=[]
            for a in dict.fromkeys([s.var(i) for i in range(len(ctx))]+list(self.scope_terms())):
                self.trial()
                if safe_try(lambda: (self.k.check(a,goal,ctx),True)[1]): found.append(a)
            if len(found)>1: raise Ambiguous('multiple assumption witnesses; use exact')
            require(len(found)==1,'assumption found no witness'); q=found[0]
        elif t[0]=='rfl':
            h,args=spine(goal); require(h==s.const('Eq') and len(args)==3 and 'eq_refl' in self.k.env,'rfl requires explicit Eq goal and checked eq_refl declaration')
            q=s.app(s.app(s.const('eq_refl'),args[0]),args[1]); self.k.check(q,goal,ctx)
        else: raise s.Reject('unknown tactic')
        self.events.append({'rule':t[0],'witness':q}); return q
    def declaration(self,kind,name,bs,ty,val):
        self.k.budget=s.Budget(self.lim.steps); self.events=[]; self.trials=0; names=(); ctx=(); domains=[]
        implicit=sum(x[2] for x in bs); bound(implicit<=self.lim.max_implicit,'implicit binder limit')
        for n,a,_ in bs:
            d=self.elab(a,names,ctx); self.k.sort_of(d,ctx); domains.append(d); names=(n,)+names; ctx=(d,)+ctx
        goal=self.elab(ty,names,ctx); self.k.sort_of(goal,ctx)
        value=self.tactics(val[1],goal,names,ctx) if val[0]=='by' else self.elab(val,names,ctx,goal)
        for d in reversed(domains): goal=s.pi(d,goal); value=s.lam(d,value)
        elapsed=self.k.budget.used; before=self.k.total_steps; self.k.add(name,s.Decl(kind,goal,value)); kernel=self.k.total_steps-before
        self.total+=elapsed+kernel; bound(self.total<=self.lim.max_total_work,'total logical work limit')
        self.signatures[name]=implicit
        return elapsed,kernel

def compile_source(raw,scope=None,lim=Limits()):
    bound(len(raw)<=lim.max_bytes,'source byte limit'); scope=scope_normalize(scope); text=raw.decode('utf-8')
    el=Elaborator(lim,scope); records=[]; decl_hashes={}; prefix=objhash([PROFILE,scope,asdict(lim)])
    try:
        for kind,n,bs,ty,val,start,end in Parser(text,lim).declarations():
            try: ew,kw=el.declaration(kind,n,bs,ty,val)
            except (s.Reject,Abstain) as exc:
                if isinstance(exc,s.Reject) and resource_error(exc): raise Abstain(str(exc)) from exc
                raise type(exc)(f'{n}: {exc}') from exc
            d=el.k.env[n]; dh=objhash([n,d.kind,d.typ,d.value]); dep=sorted(s.dependencies(d.typ)|s.dependencies(d.value))
            row={'name':n,'kind':kind,'span_chars':[start,end],'source_slice_sha256':digest(text[start:end].encode()),'context_prefix_sha256':prefix,'declaration_sha256':dh,'direct_dependencies':{x:decl_hashes.get(x,'kernel-primitive:'+s.NAT_PROFILE) for x in dep},'implicit_prefix':el.signatures[n],'elaboration_work':ew,'kernel_work':kw,'decisions':el.events}
            if kind=='theorem': row['statement_sha256']=s.statement_digest(el.k,n)
            records.append(row); decl_hashes[n]=dh; prefix=objhash([prefix,dh,el.signatures[n]])
        for n in scope['candidates']: require(n in ('Prop','Type') or n in el.k.env or s.primitive(n),'scope candidate never declared: '+n)
        blob,q=dag.pack(el.k); require(q.env==el.k.env,'independent kernel replay mismatch')
        core=''.join(f'({d.kind} {n} {s.pretty(d.typ)} {s.pretty(d.value)})\n' for n,d in el.k.env.items()).encode()
        bound(max(len(core),len(blob))<=lim.max_receipt_bytes,'certificate output limit')
        receipt={'profile':PROFILE,'implementation_sha256':implementation_hashes(),'source_sha256':digest(raw),'scope':scope,'scope_sha256':objhash(scope),'limits':asdict(lim),'kernel_profile':s.NAT_PROFILE,'core_sha256':digest(core),'dag_sha256':digest(blob),'records':records,'semantic_status':'mechanical-and-frontend-replay-only','external_obligations':[{'obligation':x,'status':'UNVERIFIED'} for x in scope['obligations']]}
        bound(len(canonical(receipt))<=lim.max_receipt_bytes,'receipt size limit')
        return core,blob,receipt
    except (RecursionError,MemoryError) as exc: raise Abstain(type(exc).__name__) from exc
    except s.Reject as exc:
        if resource_error(exc): raise Abstain(str(exc)) from exc
        raise

def verify_bundle(raw,scope,lim,core,blob,receipt):
    normalized=scope_normalize(scope)
    require(type(receipt) is dict,'invalid receipt')
    if receipt.get('source_sha256')!=digest(raw) or receipt.get('scope_sha256')!=objhash(normalized) or receipt.get('limits')!=asdict(lim) or receipt.get('profile')!=PROFILE or receipt.get('implementation_sha256')!=implementation_hashes(): raise Stale('source, scope, profile or resource contract changed; re-elaborate')
    require(receipt.get('core_sha256')==digest(core) and receipt.get('dag_sha256')==digest(blob),'artifact digest mismatch')
    newcore,newblob,newreceipt=compile_source(raw,normalized,lim)
    require(newcore==core and newblob==blob and canonical(newreceipt)==canonical(receipt),'source-to-certificate replay mismatch')
    return newreceipt

def residual_conflicts(portfolio,expanded_edges):
    """Finite supplied conflict model: residual edges not hit by old portfolio."""
    p=frozenset(portfolio); return frozenset(frozenset(e) for e in expanded_edges if p.isdisjoint(e))
def minimal_repairs(portfolio,expanded_edges,max_features=16):
    from itertools import combinations
    residual=residual_conflicts(portfolio,expanded_edges)
    if frozenset() in residual: return []
    universe=sorted(set().union(*residual)); bound(len(universe)<=max_features,'repair search feature limit')
    out=[]
    for i in range(len(universe)+1):
        for a in combinations(universe,i):
            a=frozenset(a)
            if not any(b<=a for b in out) and all(a&e for e in residual): out.append(a)
    return out

def surface(t,names=(),avoid=None):
    """Explicit human-syntax printer; not used by the parser or elaborator."""
    if avoid is None: avoid=s.dependencies(t)
    k=t[0]
    if k=='s': return 'Prop' if t[1]==0 else 'Type' if t[1]==1 else f'Sort {t[1]}'
    if k=='c': return '@'+t[1]
    if k=='v': return names[t[1]]
    if k=='a':
        h,args=spine(t); return '('+' '.join(surface(x,names,avoid) for x in [h]+args)+')'
    i=len(names)
    while f'_b{i}' in avoid or f'_b{i}' in names: i+=1
    n=f'_b{i}'; return f'({"forall" if k=="p" else "fun"} ({n} : {surface(t[1],names,avoid)}) {"," if k=="p" else "=>"} {surface(t[2],(n,)+names,avoid)})'
def render(env): return ''.join(f'{d.kind} {n} : {surface(d.typ)} := {surface(d.value)}\n' for n,d in env.items())
def write_bundle(out,core,blob,receipt):
    out=Path(out); require(not out.exists(),'output bundle already exists'); tmp=Path(tempfile.mkdtemp(prefix='.seedlean-',dir=out.parent))
    try:
        (tmp/'certificate.sl').write_bytes(core); (tmp/'certificate.sld').write_bytes(blob); (tmp/'receipt.json').write_bytes(canonical(receipt)+b'\n')
        os.rename(tmp,out)
    finally:
        if tmp.exists(): shutil.rmtree(tmp)

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION); sp=p.add_subparsers(dest='cmd',required=True)
    for c in ('compile','verify'):
        q=sp.add_parser(c); q.add_argument('source'); q.add_argument('--scope'); q.add_argument('--steps',type=int,default=Limits.steps); q.add_argument('--max-trials',type=int,default=Limits.max_trials); q.add_argument('--max-bytes',type=int,default=Limits.max_bytes)
        if c=='compile': q.add_argument('-o','--output',required=True)
        else: q.add_argument('bundle'); q.add_argument('--mode',choices=['auto','full','disk'],default='auto')
    q=sp.add_parser('render'); q.add_argument('core'); q.add_argument('-o','--output',required=True)
    a=p.parse_args(argv)
    try:
        if a.cmd=='render':
            require(not Path(a.output).exists(),'output already exists'); Path(a.output).write_text(render(s.load(a.core).env),encoding='utf-8'); return 0
        lim=Limits(steps=a.steps,max_trials=a.max_trials,max_bytes=a.max_bytes); require(min(a.steps,a.max_trials,a.max_bytes)>0,'limits must be positive')
        raw=read_bounded(a.source,lim.max_bytes); scope=parse_json(read_bounded(a.scope,65536)) if a.scope else None
        if a.cmd=='compile':
            core,blob,receipt=compile_source(raw,scope,lim); write_bundle(a.output,core,blob,receipt)
        else:
            b=Path(a.bundle); receipt=parse_json(read_bounded(b/'receipt.json',lim.max_receipt_bytes+1)); core=read_bounded(b/'certificate.sl',lim.max_receipt_bytes); blob=read_bounded(b/'certificate.sld',lim.max_receipt_bytes)
            receipt=verify_bundle(raw,scope,lim,core,blob,receipt)
            pins={r['name']:r['statement_sha256'] for r in receipt['records'] if 'statement_sha256' in r}
            # Verify the captured bytes, not a mutable original path.
            with tempfile.TemporaryDirectory() as td:
                f=Path(td)/'checked.sld'; f.write_bytes(blob); meta.verify(f,mode=a.mode,pins=pins)
        print(f'ACCEPT: {len(receipt["records"])} declarations; {sum(r["kind"]=="theorem" for r in receipt["records"])} theorems; scope {receipt["scope_sha256"]}; external obligations UNVERIFIED')
        return 0
    except Stale as exc: print('STALE:',exc,file=sys.stderr); return 3
    except (Abstain,MemoryError,RecursionError) as exc: print('ABSTAIN:',exc,file=sys.stderr); return 2
    except (s.Reject,OSError,UnicodeError,ValueError,TypeError,KeyError) as exc:
        if isinstance(exc,meta.Exhausted) or resource_error(exc): print('ABSTAIN:',exc,file=sys.stderr); return 2
        print('REJECT:',exc,file=sys.stderr); return 1
if __name__=='__main__': sys.exit(main())
