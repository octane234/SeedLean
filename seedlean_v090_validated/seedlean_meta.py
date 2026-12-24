#!/usr/bin/env python3
"""SeedLean 0.4.1: shared SLD dictionary, packed indices, disk-backed planning."""
import argparse
from array import array
from contextlib import contextmanager
from dataclasses import dataclass, asdict
import errno, hashlib, json, os, sqlite3, struct, sys, tempfile
from pathlib import Path
import seedlean as s
import seedlean_dag as d
import seedlean_stream as m

VERSION='0.4.1'
require=m.require; limit=m.limit; Exhausted=m.Exhausted
# Standard widths are checked rather than assumed on unusual Python builds.
assert array('I').itemsize==4 and array('Q').itemsize==8 and array('q').itemsize==8
@dataclass(frozen=True)
class Contract(m.Contract):
    max_nodes:int=d.MAX_NODES
    max_plan_bytes:int=16*1024*1024
    max_index_bytes:int=32*1024*1024
    max_node_reads:int=5_000_000
    max_local_nodes:int=d.MAX_NODES
    full_hint_bytes:int=512*1024
    def __post_init__(self):
        super().__post_init__()
        if self.max_frame!=d.MAX_BYTES: raise ValueError('max_frame applies only to legacy SLS, use max_bytes for SLD')
        for n in ('max_nodes','max_plan_bytes','max_index_bytes','max_node_reads','max_local_nodes'):
            if not getattr(self,n): raise ValueError('positive limit required: '+n)

def zeros(code,n): return array(code,[0])*n

def addr(rec,hashes):
    if rec[0] in 'pla':
        b=bytes([d.TAGS.index(rec[0])])+hashes[32*rec[1]:32*rec[1]+32]+hashes[32*rec[2]:32*rec[2]+32]
    else: b=d.record_bytes(rec)
    return hashlib.sha256(b'SeedLean/node/v1\0'+b).digest()

def record(r,i):
    tag=r.byte(); require(tag<len(d.TAGS),'unknown node tag'); tag=d.TAGS[tag]
    if tag=='c': return (tag,r.name())
    if tag in ('s','v'):
        n=r.uint(); require(n<=9999 if tag=='s' else n<d.MAX_DEPTH,'sort or index limit'); return (tag,n)
    a,b=r.uint(),r.uint(); require(a<i and b<i,'forward/cyclic node reference'); return (tag,a,b)

def declaration(r,n):
    kind=r.byte(); require(kind in (0,1),'invalid declaration kind')
    name=r.name(); require(not s.reserved_primitive(name),'reserved declaration')
    t,v=r.uint(),r.uint(); require(t<n and v<n,'invalid root'); return kind,name,t,v

class CopyReader:
    """Consume bounded bytes; hash and snapshot the exact bytes consumed."""
    def __init__(self,source,snapshot,c):
        self.source=source; self.snapshot=snapshot; self.c=c; self.i=0; self.h=hashlib.sha256()
    def read(self,n,hashed=True):
        limit(self.i+n<=min(self.c.max_bytes,d.MAX_BYTES),'input byte limit')
        b=m.exact(self.source,n); self.snapshot.seek(self.i); self.snapshot.write(b); self.i+=n
        if hashed: self.h.update(b)
        return b
    byte=d.Reader.byte; uint=d.Reader.uint; name=d.Reader.name

class Plan:
    """Packed fixed-width vectors; variable-length names/hash index and edges on disk."""
    def __init__(self,snapshot,edges,db,c):
        self.snapshot=snapshot; self.edgefile=edges; self.db=db; self.c=c
        self.packed_bytes=0; self.local_peak=0; self.node_reads=0; self.node_read_bytes=0; self.edge_count=0; self.expanded=0
    def charge(self,n):
        limit(self.packed_bytes+n<=self.c.max_plan_bytes,'packed metadata budget'); self.packed_bytes+=n
    def allocate_nodes(self,n):
        self.charge(49*n); self.n=n
        self.noff=zeros('Q',n); self.nlen=zeros('I',n); self.size=zeros('I',n); self.depth=bytearray(n); self.hashes=bytearray(32*n)
    def allocate_decls(self,n):
        # offsets, lengths, roots, expanded, last, edge starts, kind, digest, seen, sweep arrays
        self.charge(69*n+8); self.count=n
        self.off=zeros('Q',n); self.length=zeros('I',n); self.t=zeros('I',n); self.v=zeros('I',n); self.weight=zeros('I',n); self.last=zeros('I',n);
        for i in range(n): self.last[i]=i
        self.estart=zeros('Q',n+1); self.kind=bytearray(n); self.dhash=bytearray(32*n)
        # 8+4+4+4+4+4+8+1+32=69 bytes per declaration.
    def at(self,offset,n):
        self.snapshot.seek(offset); return m.exact(self.snapshot,n)
    def raw_node(self,i):
        limit(self.node_reads<self.c.max_node_reads,'node read budget'); self.node_reads+=1
        raw=self.at(self.noff[i],self.nlen[i]); self.node_read_bytes+=len(raw)
        r=d.Reader(raw); rec=record(r,i)
        require(r.i==len(raw) and addr(rec,self.hashes)==self.hashes[32*i:32*i+32],'snapshot node changed')
        return rec
    def name_id(self,name):
        row=self.db.execute('SELECT id FROM names WHERE name=?',(name,)).fetchone(); return None if row is None else row[0]
    def name(self,i):
        row=self.db.execute('SELECT name FROM names WHERE id=?',(i,)).fetchone(); require(row is not None,'missing name index'); return row[0]
    def decode_decl(self,i,visit=None,materialize=True):
        raw=self.at(self.off[i],self.length[i]); require(hashlib.sha256(raw).digest()==self.dhash[32*i:32*i+32],'snapshot declaration changed')
        r=d.Reader(raw); kind,name,t,v=declaration(r,self.n)
        require(r.i==len(raw) and (kind,t,v)==(self.kind[i],self.t[i],self.v[i]) and name==self.name(i),'declaration index changed')
        # Iterative postorder: no self-referential closure or retained term graph.
        memo={}; refs=set(); todo=[(v,None),(t,None)]
        while todo:
            j,rec=todo.pop()
            if j in memo: continue
            if rec is None:
                rec=self.raw_node(j); tag=rec[0]
                if tag in 'pla':
                    todo.extend(((j,rec),(rec[2],None),(rec[1],None))); continue
                if tag=='c' and not s.primitive(rec[1]): refs.add(rec[1])
            limit(len(memo)<self.c.max_local_nodes,'local dictionary budget')
            if visit is not None: visit(j)
            if materialize: memo[j]=(rec[0],memo[rec[1]],memo[rec[2]]) if rec[0] in 'pla' else rec
            else: memo[j]=None
        self.local_peak=max(self.local_peak,len(memo))
        decl=s.Decl('theorem' if kind else 'def',memo[t],memo[v]) if materialize else None
        return name,decl,refs
    def deps(self,i):
        self.edgefile.seek(self.estart[i]*4)
        for _ in range(self.estart[i+1]-self.estart[i]): yield struct.unpack('>I',m.exact(self.edgefile,4))[0]
    def index_bytes(self): return self.db.execute('PRAGMA page_count').fetchone()[0]*self.db.execute('PRAGMA page_size').fetchone()[0]
    def metrics(self):
        return {'unique_nodes':self.n,'expanded_nodes':self.expanded,'dependency_edges':self.edge_count,'conservative_live_peak':self.max_live,'conservative_live_expanded_peak':self.max_live_expanded,'packed_metadata_bytes':self.packed_bytes,'packed_retained_bytes':49*self.n+69*self.count+8,'edge_disk_bytes':4*self.edge_count,'index_disk_bytes':self.index_bytes(),'snapshot_bytes':self.stream_bytes,'local_dictionary_peak_nodes':self.local_peak,'node_reads':self.node_reads,'node_read_bytes':self.node_read_bytes}

@contextmanager
def workspace(path,c):
    with tempfile.TemporaryDirectory(prefix='seedlean041-') as td, tempfile.TemporaryFile('w+b',dir=td) as snapshot, tempfile.TemporaryFile('w+b',dir=td) as edges:
        db=sqlite3.connect(str(Path(td)/'plan.sqlite'))
        try:
            db.execute('PRAGMA journal_mode=OFF'); db.execute('PRAGMA synchronous=OFF'); db.execute('PRAGMA temp_store=FILE'); db.execute('PRAGMA cache_size=-64'); db.execute('PRAGMA mmap_size=0')
            page=db.execute('PRAGMA page_size').fetchone()[0]; limit(c.max_index_bytes>=page*5,'disk index budget too small')
            db.execute('PRAGMA max_page_count='+str(c.max_index_bytes//page))
            db.execute('CREATE TABLE hashes (hash BLOB PRIMARY KEY, id INTEGER NOT NULL) WITHOUT ROWID')
            db.execute('CREATE TABLE names (id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE)')
            with open(path,'rb') as source: plan=preflight(source,snapshot,edges,db,c)
            yield plan
        except sqlite3.Error as e:
            if getattr(e,'sqlite_errorcode',None) in (sqlite3.SQLITE_FULL,sqlite3.SQLITE_NOMEM): raise Exhausted('disk index resource exhausted') from e
            raise m.FormatError('disk index failure: '+str(e)) from e
        finally: db.close()

def preflight(source,snapshot,edges,db,c):
    p=Plan(snapshot,edges,db,c); r=CopyReader(source,snapshot,c)
    require(r.read(len(d.HEADER))==d.HEADER,'wrong DAG profile')
    n=r.uint(); require(0<n<=d.MAX_NODES,'wire node count'); limit(n<=c.max_nodes,'node count budget'); p.allocate_nodes(n)
    for i in range(n):
        start=r.i; rec=record(r,i); h=addr(rec,p.hashes)
        # Content-address equality cannot silently merge a different record.
        try: db.execute('INSERT INTO hashes VALUES (?,?)',(h,i))
        except sqlite3.IntegrityError as e: raise m.FormatError('duplicate node or content address collision') from e
        if rec[0] in 'pla':
            a,b=rec[1:]; size=1+p.size[a]+p.size[b]; depth=1+max(p.depth[a],p.depth[b])
        else: size=depth=1
        require(size<=d.MAX_EXPANDED and depth<=d.MAX_DEPTH,'wire term expansion/depth limit')
        p.noff[i]=start; p.nlen[i]=r.i-start; p.size[i]=size; p.depth[i]=depth; p.hashes[32*i:32*i+32]=h
    count=r.uint(); require(0<count<=d.MAX_DECLS,'wire declaration count'); limit(count<=c.max_decls,'declaration budget'); p.allocate_decls(count)
    # Global canonical first-encounter postorder, using one packed byte per node.
    p.charge(n); seen=bytearray(n); next_id=0
    def visit(j):
        nonlocal next_id
        if not seen[j]:
            require(j==next_id,'noncanonical node order or unreachable padding'); seen[j]=1; next_id+=1
    for i in range(count):
        start=r.i; kind,name,t,v=declaration(r,n)
        try: db.execute('INSERT INTO names VALUES (?,?)',(i,name))
        except sqlite3.IntegrityError as e: raise m.FormatError('duplicate declaration') from e
        p.off[i]=start; p.length[i]=r.i-start; p.kind[i]=kind; p.t[i]=t; p.v[i]=v
        raw=p.at(start,p.length[i]); p.dhash[32*i:32*i+32]=hashlib.sha256(raw).digest()
        weight=p.size[t]+p.size[v]; p.weight[i]=weight; p.expanded+=weight
        require(weight<=d.MAX_EXPANDED and p.expanded<=d.MAX_TOTAL,'wire expanded declaration limit'); limit(p.expanded<=c.max_expanded,'expanded occurrence budget')
        # Only one declaration's reachable dictionary subset is materialized.
        _,decl,refs=p.decode_decl(i,visit,materialize=False); del decl
        deps=[]
        for ref in refs:
            j=p.name_id(ref); require(j is not None and j<i,'unknown, self or forward dependency'); deps.append(j)
        p.edge_count+=len(deps); limit(p.edge_count<=c.max_edges,'dependency edge budget')
        for j in sorted(deps): edges.write(struct.pack('>I',j))
        p.estart[i+1]=p.edge_count
    require(next_id==n,'unreachable nodes'); del seen
    require(r.read(32,False)==r.h.digest(),'checksum mismatch'); require(not source.read(1),'trailing bytes'); snapshot.flush(); edges.flush(); p.stream_bytes=r.i
    # Reverse propagation over disk-backed CSR; packed difference arrays for sweep.
    for i in range(count-1,-1,-1):
        for j in p.deps(i): p.last[j]=max(p.last[j],p.last[i])
    p.charge(16*(count+1)); diff=zeros('q',count+1); weights=zeros('q',count+1)
    for i in range(count):
        diff[i]+=1; diff[p.last[i]+1]-=1; weights[i]+=p.weight[i]; weights[p.last[i]+1]-=p.weight[i]
    a=b=p.max_live=p.max_live_expanded=0
    for x,y in zip(diff,weights):
        a+=x; b+=y; p.max_live=max(p.max_live,a); p.max_live_expanded=max(p.max_live_expanded,b)
    db.commit(); return p

class Env(m.CheckedEnv):
    """Only admitted names are visible; reconstruct from verified shared dictionary."""
    def __init__(self,p,c,policy): super().__init__(p.snapshot,p,c,policy)
    def __iter__(self):
        for i in range(self.admitted): yield self.plan.name(i)
    def __contains__(self,name):
        i=self.plan.name_id(name); return i is not None and i<self.admitted
    def read_frame(self,i): return self.plan.decode_decl(i)[1]
    def __getitem__(self,name):
        i=self.plan.name_id(name)
        if i is None or i>=self.admitted: raise KeyError(name)
        v=self.cache.get(i)
        if v is not None: return v
        limit(self.reloads<self.c.max_reloads,'declaration reload budget'); self.reloads+=1
        before=self.plan.node_read_bytes; n,v,_=self.plan.decode_decl(i); require(n==name,'name index changed'); self.reload_bytes+=self.plan.node_read_bytes-before+self.plan.length[i]
        self.cache.put(i,v,self.plan.weight[i]); return v
    def __setitem__(self,name,decl):
        i=self.admitted; require(i<self.plan.count and name==self.plan.name(i) and self.pending is decl,'unchecked publication')
        self.admitted+=1; self.cache.put(i,decl,self.plan.weight[i])

def admit_one(k,c,name,decl):
    remaining=c.total_steps-k.total_steps; limit(remaining>0,'total logical work budget')
    k.steps=min(c.steps,remaining)
    try: k.add(name,decl)
    except s.Reject as e:
        if isinstance(e,Exhausted) or 'resource budget exhausted' in str(e): raise Exhausted(str(e)) from e
        raise

def check_plan(p,c,policy='live',fingerprints=True,pins=None):
    pins=pins or {}; require(policy in ('live','lru'),'bad policy'); require(not pins or fingerprints,'pins require fingerprints')
    k=m.CachedKernel(c); env=Env(p,c,policy); k.env=env; result={}; theorems=0
    start_reads=p.node_reads; start_bytes=p.node_read_bytes
    for i in range(p.count):
        name,decl,_=p.decode_decl(i); env.pending=decl
        try: admit_one(k,c,name,decl)
        finally: env.pending=None
        if decl.kind=='theorem':
            theorems+=1
            if fingerprints:
                result[name]=s.statement_digest(k,name); require(name not in pins or result[name]==pins[name],'statement fingerprint mismatch: '+name)
        env.finish(i); del decl
    require(pins.keys()<=result.keys(),'missing expected theorem')
    return {'mode':'disk','declarations':len(env),'theorems':theorems,'declared_axioms':0,'work_units':k.total_steps,'fingerprints':result,**p.metrics(),'check_node_reads':p.node_reads-start_reads,'check_node_read_bytes':p.node_read_bytes-start_bytes,'reloads':env.reloads,'reload_bytes':env.reload_bytes,'env_cache_peak_entries':env.cache.peak_entries,'env_cache_peak_expanded':env.cache.peak_nodes,'dead_evictions':env.dead_evictions,'infer_cache_hits':k.memo.hits,'saved_infer_work':k.saved_infer_work}

def bounded_blob(path,c):
    with open(path,'rb') as f:
        n=os.fstat(f.fileno()).st_size; limit(n<=min(c.max_bytes,d.MAX_BYTES),'input byte budget'); b=f.read(n+1); require(len(b)==n and not f.read(1),'file size changed'); return b

def verify_full(path,c,fingerprints,pins):
    b=bounded_blob(path,c); r=d.Reader(b); require(r.read(len(d.HEADER))==d.HEADER,'wrong DAG profile'); limit(r.uint()<=c.max_nodes,'node budget')
    entries,stats=d.decode(b); limit(len(entries)<=c.max_decls and stats['expanded_nodes']<=c.max_expanded,'declaration/expansion budget')
    k=m.CachedKernel(c); result={}; edges=0; theorems=0
    for name,decl in entries:
        refs={x for x in s.dependencies(decl.typ)|s.dependencies(decl.value) if not s.primitive(x)}; edges+=len(refs); limit(edges<=c.max_edges,'edge budget'); require(refs<=k.env.keys(),'unknown, self or forward dependency')
        admit_one(k,c,name,decl)
        if decl.kind=='theorem':
            theorems+=1
            if fingerprints: result[name]=s.statement_digest(k,name); require(name not in pins or result[name]==pins[name],'statement fingerprint mismatch')
    require(pins.keys()<=result.keys(),'missing expected theorem')
    return {'mode':'full','declarations':len(k.env),'theorems':theorems,'declared_axioms':0,'work_units':k.total_steps,'fingerprints':result,'dependency_edges':edges,**stats,'reloads':0}

def disk_required(c):
    return (c.env_entries!=32 or c.env_nodes!=100000 or c.max_reloads!=1000000 or c.max_node_reads!=5_000_000 or c.max_local_nodes!=d.MAX_NODES or c.max_plan_bytes!=16*1024*1024 or c.max_index_bytes!=32*1024*1024)

def select_mode(path,c):
    # Heuristic, not a bound; header is untrusted and rechecked by selected path.
    with open(path,'rb') as f:
        size=os.fstat(f.fileno()).st_size; limit(size<=min(c.max_bytes,d.MAX_BYTES),'input byte budget'); r=d.Reader(f.read(len(d.HEADER)+5)); require(r.read(len(d.HEADER))==d.HEADER,'wrong DAG profile'); nodes=r.uint(); limit(nodes<=c.max_nodes,'node budget')
    estimate=512*nodes+32*size
    # Full mode has no eviction. Explicit nondefault cache/reload constraints select disk.
    return ('disk' if disk_required(c) or estimate>c.full_hint_bytes or c.max_decls!=10000 or c.max_edges!=250000 or c.max_expanded!=2000000 else 'full'),estimate

def verify(path,c=Contract(),mode='auto',policy='live',fingerprints=True,pins=None):
    pins=pins or {}; require(not pins or fingerprints,'pins require fingerprints'); require(mode in ('auto','full','disk') and policy in ('live','lru'),'bad mode or policy')
    requested=mode; estimate=None
    if mode=='auto': mode,estimate=select_mode(path,c)
    if mode=='full':
        require(not disk_required(c),'full mode cannot honor nondefault disk-only contracts; select disk')
        result=verify_full(path,c,fingerprints,pins)
    else:
        with workspace(path,c) as p: result=check_plan(p,c,policy,fingerprints,pins)
    result.update(requested_mode=requested,full_estimate_B=estimate,contract=asdict(c),policy=policy if mode=='disk' else 'none'); return result

def main(argv=None):
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('--version',action='version',version=VERSION); sub=ap.add_subparsers(dest='command',required=True)
    for cmd in ('check','inspect'):
        q=sub.add_parser(cmd); q.add_argument('file'); q.add_argument('--mode',choices=('auto','full','disk'),default='auto'); q.add_argument('--policy',choices=('live','lru'),default='live'); q.add_argument('--no-fingerprints',action='store_true'); q.add_argument('--expect',action='append',default=[])
        for n,v in asdict(Contract()).items(): q.add_argument('--'+n.replace('_','-'),type=int,default=v)
    a=ap.parse_args(argv)
    try:
        c=Contract(**{n:getattr(a,n) for n in asdict(Contract())}); pins={}
        for x in a.expect:
            n,sep,h=x.partition('='); require(sep and len(h)==64 and all(k in '0123456789abcdef' for k in h) and n not in pins,'invalid pin'); pins[n]=h
        if a.command=='inspect':
            with workspace(a.file,c) as p: print(json.dumps(p.metrics(),indent=2))
            print('STRUCTURE ONLY; no proof verification',file=sys.stderr)
        else:
            r=verify(a.file,c,a.mode,a.policy,not a.no_fingerprints,pins); print('ACCEPT: '+str(r['declarations'])+' declarations; '+str(r['theorems'])+' theorems; 0 declared axioms; '+str(r['work_units'])+' work units'); print(json.dumps(r,indent=2))
        return 0
    except (Exhausted,MemoryError,RecursionError) as e: print('ABSTAIN: '+(str(e) or type(e).__name__),file=sys.stderr); return 2
    except OSError as e:
        if e.errno in (errno.ENOSPC,errno.ENOMEM,getattr(errno,'EDQUOT',-1)):
            print('ABSTAIN: '+str(e),file=sys.stderr); return 2
        print('REJECT: '+str(e),file=sys.stderr); return 1
    except (s.Reject,UnicodeError,ValueError) as e: print('REJECT: '+str(e),file=sys.stderr); return 1
if __name__=='__main__': sys.exit(main())
