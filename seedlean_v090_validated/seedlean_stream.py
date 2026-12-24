#!/usr/bin/env python3
"""SeedLean 0.4: framed streaming, checked disk backing and bounded caches.
The inherited type theory and admission rules are unchanged.
"""
import argparse
from collections import OrderedDict
from collections.abc import MutableMapping
from dataclasses import dataclass, asdict
import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
import seedlean as s
import seedlean_dag as d

VERSION = '0.4.0'
HEADER = b'SLS\x04' + hashlib.sha256(b'SeedLean stream v1\0'+d.HEADER).digest()
class Exhausted(s.Reject): pass
class FormatError(s.Reject): pass

def require(ok, msg):
    if not ok: raise FormatError(msg)
def limit(ok, msg):
    if not ok: raise Exhausted(msg)
def u32(n): return struct.pack('>I', n)
def get32(b): return struct.unpack('>I', b)[0]
def exact(f,n):
    b=f.read(n)
    require(len(b)==n,'truncated stream')
    return b

@dataclass(frozen=True)
class Contract:
    max_bytes:int=64*1024*1024
    max_frame:int=d.MAX_BYTES
    max_decls:int=10000
    max_edges:int=250000
    max_expanded:int=2000000
    steps:int=500000
    total_steps:int=100000000
    env_entries:int=32
    env_nodes:int=100000
    infer_entries:int=0
    infer_nodes:int=100000
    max_reloads:int=1000000
    def __post_init__(self):
        for n,v in asdict(self).items():
            if type(v) is not int or v<0: raise ValueError('nonnegative integer required: '+n)
        for n in ('max_bytes','max_frame','max_decls','max_expanded','steps','total_steps'):
            if getattr(self,n)==0: raise ValueError('positive limit required: '+n)

@dataclass(frozen=True,slots=True)
class Frame:
    name:str
    offset:int
    length:int
    digest:bytes
    nodes:int
    expanded:int
    deps:tuple
    theorem:bool

@dataclass(slots=True)
class Plan:
    frames:list
    index:dict
    last:list
    direct_edges:int
    expanded:int
    max_live:int
    max_live_expanded:int
    stream_bytes:int


def decode_frame(blob):
    entries,stats=d.decode(blob)
    require(len(entries)==1,'each frame must contain exactly one declaration')
    return entries[0],stats


def plan_stream(source, snapshot, c):
    """Copy/validate one bounded frame at a time, not a whole library.
    The snapshot is private to this verification. No input is trusted by hash alone.
    """
    h=hashlib.sha256(); size=0
    def copy(n,hashed=True):
        nonlocal size
        limit(size+n<=c.max_bytes,'stream byte budget exhausted')
        b=exact(source,n); snapshot.write(b); size+=n
        if hashed: h.update(b)
        return b
    require(copy(len(HEADER))==HEADER,'wrong stream format or kernel profile')
    count=get32(copy(4)); require(count>0,'empty stream')
    limit(count<=c.max_decls,'declaration budget exhausted')
    frames=[]; index={}; edges=expanded=0
    for i in range(count):
        n=get32(copy(4)); require(n>0,'empty frame')
        limit(n<=min(c.max_frame,d.MAX_BYTES),'frame byte budget exhausted')
        offset=size; blob=copy(n)
        (name,decl),stats=decode_frame(blob)
        require(name not in index,'duplicate declaration: '+name)
        refs=s.dependencies(decl.typ)|s.dependencies(decl.value)
        refs={r for r in refs if not s.primitive(r)}
        require(refs<=index.keys(),'unknown, self or forward dependency: '+name)
        deps=tuple(sorted(index[r] for r in refs))
        edges+=len(deps); expanded+=stats['expanded_nodes']
        limit(edges<=c.max_edges,'dependency edge budget exhausted')
        limit(expanded<=c.max_expanded,'expanded occurrence budget exhausted')
        frames.append(Frame(name,offset,n,hashlib.sha256(blob).digest(),stats['unique_nodes'],stats['expanded_nodes'],deps,decl.kind=='theorem'))
        index[name]=i
        del blob,decl,refs,deps
    require(copy(32,False)==h.digest(),'stream checksum mismatch')
    require(not source.read(1),'trailing stream bytes'); snapshot.flush()
    # Backward propagation accounts for delta unfolding through any ancestor.
    last=list(range(count))
    for i in range(count-1,-1,-1):
        for j in frames[i].deps: last[j]=max(last[j],last[i])
    diff=[0]*(count+1); weight=[0]*(count+1)
    for i,f in enumerate(frames):
        diff[i]+=1; diff[last[i]+1]-=1
        weight[i]+=f.expanded; weight[last[i]+1]-=f.expanded
    a=b=peak=peakw=0
    for x,y in zip(diff,weight):
        a+=x; b+=y; peak=max(peak,a); peakw=max(peakw,b)
    return Plan(frames,index,last,edges,expanded,peak,peakw,size)

class BoundedCache:
    """Exact entry and expanded-occurrence bounds, not byte/RSS bounds."""
    def __init__(self,entries,nodes):
        self.entries=entries; self.nodes=nodes; self.data=OrderedDict(); self.weight=0
        self.peak_entries=0; self.peak_nodes=0; self.evictions=0; self.hits=0; self.misses=0
    def get(self,key):
        if key not in self.data:
            self.misses+=1; return None
        self.hits+=1; self.data.move_to_end(key); return self.data[key][0]
    def drop(self,key):
        _,w=self.data.pop(key); self.weight-=w; self.evictions+=1
    def put(self,key,value,w):
        if key in self.data: self.drop(key)
        if not self.entries or w>self.nodes: return
        while self.data and (len(self.data)>=self.entries or self.weight+w>self.nodes):
            self.drop(next(iter(self.data)))
        self.data[key]=(value,w); self.weight+=w
        self.peak_entries=max(self.peak_entries,len(self.data)); self.peak_nodes=max(self.peak_nodes,self.weight)
    def clear(self):
        self.data.clear(); self.weight=0

class CheckedEnv(MutableMapping):
    """Only admitted declarations become visible; eviction never confers trust.
    Mapping reads may reconstruct checked frames, never future/unadmitted frames.
    """
    def __init__(self,snapshot,plan,c,policy):
        self.snapshot=snapshot; self.plan=plan; self.c=c; self.policy=policy
        self.cache=BoundedCache(c.env_entries,c.env_nodes)
        self.admitted=0; self.pending=None; self.reloads=0; self.reload_bytes=0; self.dead_evictions=0
    def __len__(self): return self.admitted
    def __iter__(self):
        for i in range(self.admitted): yield self.plan.frames[i].name
    def __contains__(self,name):
        i=self.plan.index.get(name); return i is not None and i<self.admitted
    def read_frame(self,i):
        f=self.plan.frames[i]; self.snapshot.seek(f.offset); blob=exact(self.snapshot,f.length)
        require(hashlib.sha256(blob).digest()==f.digest,'snapshot frame changed')
        (name,decl),_=decode_frame(blob); require(name==f.name,'snapshot frame name mismatch')
        return decl
    def __getitem__(self,name):
        if name not in self: raise KeyError(name)
        i=self.plan.index[name]; f=self.plan.frames[i]
        # No permanent deletion: post-admission fingerprint reads and any future
        # unforeseen dependency can still reload exact admitted evidence.
        v=self.cache.get(i)
        if v is not None: return v
        limit(self.reloads<self.c.max_reloads,'checked frame reload budget exhausted')
        self.reloads+=1; self.reload_bytes+=f.length
        v=self.read_frame(i); self.cache.put(i,v,f.expanded); return v
    def __setitem__(self,name,decl):
        i=self.admitted
        require(i<len(self.plan.frames) and name==self.plan.frames[i].name and self.pending is decl,'out-of-order or unchecked publication')
        self.admitted+=1; self.cache.put(i,decl,self.plan.frames[i].expanded)
    def __delitem__(self,name): raise TypeError('cannot delete admitted declarations')
    def finish(self,i):
        if self.policy=='live':
            for j in tuple(self.cache.data):
                if self.plan.last[j]<=i:
                    self.cache.drop(j); self.dead_evictions+=1


def term_weight(terms,cap):
    todo=list(terms); n=0
    while todo:
        t=todo.pop(); n+=1
        if n>cap: return cap+1
        if t[0] in ('p','l','a'): todo.extend(t[1:])
    return n

class CachedKernel(s.Kernel):
    """Memoize exact (term, binder context) only inside a single admission.
    Cached successful inference is charged its original logical work. Environment
    is immutable during an admission; no inference result crosses that boundary.
    """
    def __init__(self,c):
        super().__init__(c.steps); self.memo=BoundedCache(c.infer_entries,c.infer_nodes)
        self.saved_infer_work=0
    def add(self,name,decl):
        self.memo.clear()
        try: return super().add(name,decl)
        finally: self.memo.clear()
    def infer(self,t,ctx=()):
        if not self.memo.entries: return super().infer(t,ctx)
        key=(t,ctx); hit=self.memo.get(key)
        if hit is not None:
            result,cost=hit
            if cost>self.budget.left: raise Exhausted('logical work budget exhausted')
            self.budget.left-=cost; self.budget.used+=cost; self.saved_infer_work+=cost
            return result
        before=self.budget.used
        result=super().infer(t,ctx); cost=self.budget.used-before
        w=term_weight((t,*ctx,result),self.memo.nodes)
        self.memo.put(key,(result,cost),w)
        return result


def verify(path,c=Contract(),policy='live',fingerprints=True,expected=None):
    if policy not in ('live','lru'): raise ValueError('unknown cache policy')
    if expected and not fingerprints: raise ValueError('pins require fingerprints')
    pins=expected or {}
    with tempfile.TemporaryFile(mode='w+b') as snapshot, open(path,'rb') as source:
        plan=plan_stream(source,snapshot,c)
        return verify_plan(snapshot,plan,c,policy,fingerprints,pins)


def verify_plan(snapshot,plan,c,policy='live',fingerprints=True,pins=None):
    # Internal helper: plan must originate from plan_stream on this snapshot.
    pins=pins or {}; result={}
    k=CachedKernel(c); env=CheckedEnv(snapshot,plan,c,policy); k.env=env
    theorems=0
    for i,f in enumerate(plan.frames):
        decl=env.read_frame(i); env.pending=decl
        remaining=c.total_steps-k.total_steps
        limit(remaining>0,'total logical work budget exhausted')
        k.steps=min(c.steps,remaining)
        try: k.add(f.name,decl)
        except s.Reject as e:
            if isinstance(e,Exhausted) or 'resource budget exhausted' in str(e): raise Exhausted(str(e)) from e
            raise
        finally: env.pending=None
        if f.theorem:
            theorems+=1
            if fingerprints:
                # Digest uses original v0.2 algorithm and admitted dependencies.
                result[f.name]=s.statement_digest(k,f.name)
                require(f.name not in pins or result[f.name]==pins[f.name],'statement fingerprint mismatch: '+f.name)
        env.finish(i); del decl
    require(pins.keys()<=result.keys(),'missing expected theorem')
    return {'declarations':len(env),'theorems':theorems,'declared_axioms':0,'work_units':k.total_steps,
            'fingerprints':result,'policy':policy,'contract':asdict(c),'stream_bytes':plan.stream_bytes,
            'expanded_nodes':plan.expanded,'dependency_edges':plan.direct_edges,'conservative_live_peak':plan.max_live,
            'conservative_live_expanded_peak':plan.max_live_expanded,
            'env_cache_peak_entries':env.cache.peak_entries,'env_cache_peak_expanded':env.cache.peak_nodes,
            'env_cache_hits':env.cache.hits,'env_cache_misses':env.cache.misses,'env_cache_evictions':env.cache.evictions,
            'dead_evictions':env.dead_evictions,'reloads':env.reloads,'reload_bytes':env.reload_bytes,
            'infer_cache_peak_entries':k.memo.peak_entries,'infer_cache_peak_expanded':k.memo.peak_nodes,
            'infer_cache_hits':k.memo.hits,'infer_cache_evictions':k.memo.evictions,'saved_infer_work':k.saved_infer_work}


def write_stream(env,path):
    """Offline writer: input is an already checked environment; verify again before publish."""
    path=Path(path); tmp=None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as f:
            tmp=Path(f.name); h=hashlib.sha256()
            def put(b): f.write(b); h.update(b)
            put(HEADER); put(u32(len(env)))
            for name,decl in env.items():
                blob=d.encode({name:decl}); put(u32(len(blob))); put(blob)
            f.write(h.digest())
        r=verify(tmp)
        if r['declarations']!=len(env): raise FormatError('writer roundtrip declaration count mismatch')
        os.replace(tmp,path); return r
    finally:
        if tmp is not None and tmp.exists(): tmp.unlink()


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION)
    sub=p.add_subparsers(dest='command',required=True)
    a=sub.add_parser('check'); a.add_argument('file'); a.add_argument('--policy',choices=('live','lru'),default='live'); a.add_argument('--expect',action='append',default=[]); a.add_argument('--no-fingerprints',action='store_true')
    for field,default in asdict(Contract()).items(): a.add_argument('--'+field.replace('_','-'),type=int,default=default)
    a=sub.add_parser('pack'); a.add_argument('file'); a.add_argument('names',nargs='*'); a.add_argument('-o','--output',required=True)
    a=sub.add_parser('inspect'); a.add_argument('file')
    args=p.parse_args(argv)
    try:
        if args.command=='pack':
            require(Path(args.file).resolve()!=Path(args.output).resolve(),'refusing to overwrite input')
            require(Path(args.output).suffix.lower()=='.sls','output must end in .sls')
            k=d.load(args.file); names=s.closure(k,args.names) if args.names else list(k.env)
            require(all(n in k.env for n in args.names),'unknown or primitive target')
            r=write_stream({n:k.env[n] for n in names},args.output)
            print(f"PACKED {len(names)}/{len(k.env)} declarations; {r['stream_bytes']} bytes")
        elif args.command=='inspect':
            with open(args.file,'rb') as f,tempfile.TemporaryFile(mode='w+b') as tmp:
                plan=plan_stream(f,tmp,Contract()); print(json.dumps({'declarations':len(plan.frames),'edges':plan.direct_edges,'live_peak':plan.max_live,'live_expanded_peak':plan.max_live_expanded,'last_use':{f.name:plan.frames[j].name for f,j in zip(plan.frames,plan.last)}},indent=2))
            print('STRUCTURE ONLY: no mathematical verification performed',file=sys.stderr)
        else:
            c=Contract(**{n:getattr(args,n) for n in asdict(Contract())}); pins={}
            for x in args.expect:
                n,sep,h=x.partition('='); require(sep and len(h)==64 and all(ch in '0123456789abcdef' for ch in h) and n not in pins,'invalid pin'); pins[n]=h
            r=verify(args.file,c,args.policy,not args.no_fingerprints,pins)
            print('ACCEPT: '+str(r['declarations'])+' declarations; '+str(r['theorems'])+' theorems; 0 declared axioms; '+str(r['work_units'])+' work units')
            print(json.dumps(r,indent=2))
        return 0
    except (Exhausted,MemoryError,RecursionError) as e:
        print('ABSTAIN: '+(str(e) or type(e).__name__),file=sys.stderr); return 2
    except (s.Reject,ValueError,UnicodeError,OSError) as e:
        print('REJECT: '+str(e),file=sys.stderr); return 1
if __name__=='__main__': sys.exit(main())
