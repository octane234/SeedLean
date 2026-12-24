#!/usr/bin/env python3
"""SeedLean 0.7.2: disk-indexed refinement replay, exact prefix-local obligations.
Shared row templates are data only: each occurrence is independently checked.
Frozen v0.7.1 rule checker is reused with bounded disk-backed premise/term tables.
"""
import argparse, collections, functools, hashlib, json, os, shutil, sqlite3, sys, tempfile, time, zlib
from pathlib import Path
from contextlib import closing
import seedlean_refine as r, seedlean as s, seedlean_dag as dag, reference_interop as oracle
import seedlean_direct as direct
VERSION='0.7.2'; MAGIC=b'SRX\x02'; MAX_LINE=256*1024; MAX_DISK=256*1024*1024
H=Path(__file__).resolve().parent
need=r.need; cap=r.cap; canon=r.canonical; integer=r.integer
RULES=tuple(sorted(r.ARITIES))
def rows_for(trace):
    """Intern exact contexts and local rule templates, not established judgments."""
    contexts={}; templates={}; groups=[]
    for n,k,t,v,roots,rows in trace['groups']:
        refs=[]
        for rule,g,a,b,ps,args in rows:
            ctx=tuple(g)
            if ctx not in contexts: contexts[ctx]=len(contexts)
            row=[RULES.index(rule),contexts[ctx],a,b,ps,args]; key=canon(row)
            if key not in templates: templates[key]=len(templates)
            refs.append(templates[key])
        groups.append([n,k,t,v,roots,refs])
    head={k:v for k,v in trace.items() if k not in ('terms','groups')}
    yield ['h',head]
    for t in trace['terms']: yield ['t',t]
    for g in contexts: yield ['c',list(g)]
    for row in templates: yield ['r',json.loads(row)]
    for n,k,t,v,roots,refs in groups:
        yield ['g',n,k,t,v,roots,len(refs)]
        for i in range(0,len(refs),64): yield ['p',refs[i:i+64]]
    yield ['e']

def uvar(n):
    need(type(n) is int and 0<=n<=2**31-1,'unsigned integer'); out=bytearray()
    while n>=128: out.append((n&127)|128); n>>=7
    out.append(n); return bytes(out)

def unpack_u(data,pos):
    n=0; start=pos
    for j in range(5):
        if pos>=len(data): raise EOFError()
        v=data[pos]; pos+=1; n|=(v&127)<<(7*j)
        if v<128:
            need(n<=2**31-1 and data[start:pos]==uvar(n),'noncanonical unsigned integer'); return n,pos
    raise r.Failure('integer overflow')

TAGS='htcrgpe'; TERM_TAGS='svcpla'
def encode_record(obj):
    tag=obj[0]; buf=bytearray([TAGS.index(tag)])
    def num(n): buf.extend(uvar(n))
    def string(x):
        b=x.encode('utf8'); num(len(b)); buf.extend(b)
    def vec(xs):
        num(len(xs));
        for n in xs: num(n)
    if tag=='h': buf.extend(canon(obj[1]))
    elif tag=='t':
        row=obj[1]; k=row[0]; num(TERM_TAGS.index(k)); string(row[1]) if k=='c' else num(row[1]);
        if k in ('p','l','a'): num(row[2])
    elif tag=='c': vec(obj[1])
    elif tag=='p':
        xs=obj[1]; num(len(xs)); prev=0
        for i in xs:
            d=i-prev; num(2*d if d>=0 else -2*d-1); prev=i
    elif tag=='r':
        op,g,a,b,ps,args=obj[1]
        for n in (op,g,a,b,*ps,*args): num(n)
    elif tag=='g':
        _,n,k,t,v,roots,count=obj; string(n); need(k in ('theorem','def'),'declaration kind'); num(int(k=='theorem'))
        for i in (t,v,*roots,count): num(i)
    return uvar(len(buf))+buf

def decode_record(data):
    need(bool(data) and data[0]<len(TAGS),'record tag'); tag=TAGS[data[0]]; pos=1
    def num():
        nonlocal pos
        try: n,pos=unpack_u(data,pos); return n
        except EOFError as e: raise r.Failure('truncated integer') from e
    def string():
        nonlocal pos
        n=num(); need(pos+n<=len(data),'truncated string'); b=data[pos:pos+n]; pos+=n; return b.decode('utf8')
    def vec(bound):
        n=num(); cap(n<=bound,'vector limit'); return [num() for _ in range(n)]
    if tag=='h':
        obj=[tag,json.loads(data[pos:],object_pairs_hook=r.no_duplicates,parse_constant=lambda x: (_ for _ in ()).throw(r.Failure('invalid JSON constant')))]; pos=len(data)
    elif tag=='t':
        k=num(); need(k<len(TERM_TAGS),'term tag'); k=TERM_TAGS[k]; row=[k,string() if k=='c' else num()];
        if k in ('p','l','a'): row.append(num())
        obj=[tag,row]
    elif tag=='c': obj=[tag,vec(r.MAX_DEPTH)]
    elif tag=='p':
        n=num(); cap(n<=64,'occurrence vector limit'); xs=[]; prev=0
        for _ in range(n):
            d=num(); prev+=d//2 if d%2==0 else -(d//2)-1; need(0<=prev<r.MAX_ROWS,'occurrence index'); xs.append(prev)
        obj=[tag,xs]
    elif tag=='r':
        op=num(); need(op<len(RULES),'rule code'); g,a,b=num(),num(),num(); np,na=r.ARITIES[RULES[op]]; obj=[tag,[op,g,a,b,[num() for _ in range(np)],[num() for _ in range(na)]]]
    elif tag=='g':
        n=string(); k=num(); need(k in (0,1),'declaration kind'); t,v=num(),num(); obj=[tag,n,'theorem' if k else 'def',t,v,[num(),num()],num()]
    else: obj=[tag]
    need(pos==len(data) and encode_record(obj)==uvar(len(data))+data,'noncanonical record'); return obj

def write_records(records,out):
    out.write(MAGIC); z=zlib.compressobj(9); digest=hashlib.sha256(); total=0; written=4; ended=False
    for row in records:
        need(not ended,'records after end'); ended=(row==['e']); line=encode_record(row); total+=len(line); cap(len(line)<=MAX_LINE and total<=r.MAX_RAW,'stream encoding size')
        digest.update(line); b=z.compress(line); written+=len(b); cap(written<=r.MAX_FILE,'stream compressed size'); out.write(b)
    need(ended,'missing end'); b=z.flush(); written+=len(b)+32; cap(written<=r.MAX_FILE,'stream compressed size'); out.write(b); out.write(digest.digest())

def read_records(path,wire_digest=None):
    """One strict zlib member, bounded chunks, canonical binary records, exact EOF."""
    with open(path,'rb') as f:
        size=os.fstat(f.fileno()).st_size; cap(size<=r.MAX_FILE,'stream input bytes'); magic=f.read(4); need(size>36 and magic==MAGIC,'stream header')
        if wire_digest is not None: wire_digest.update(magic)
        left=size-36; z=zlib.decompressobj(); buf=b''; total=0; dig=hashlib.sha256(); ended=False
        while left:
            b=f.read(min(left,16384)); need(bool(b),'truncated stream'); left-=len(b)
            if wire_digest is not None: wire_digest.update(b)
            while b:
                try: data=z.decompress(b,16384)
                except zlib.error as e: raise r.Failure('bad compressed stream') from e
                b=z.unconsumed_tail; need(not z.unused_data,'trailing compressed member'); total+=len(data); cap(total<=r.MAX_RAW,'decompressed bytes'); dig.update(data); buf+=data
                offset=0
                while offset<len(buf):
                    try: n,pos=unpack_u(buf,offset)
                    except EOFError: break
                    cap(n<=MAX_LINE,'record size'); need(n>0,'empty record')
                    if pos+n>len(buf): break
                    need(not ended,'data after end'); obj=decode_record(buf[pos:pos+n]); offset=pos+n; ended=(obj==['e']); yield obj
                buf=buf[offset:]; cap(len(buf)<=MAX_LINE+5,'record buffer'); need(not z.eof or not left,'compressed trailing bytes')
        footer=f.read(32); need(z.eof and not buf and ended and footer==dig.digest() and not f.read(1),'stream integrity or end')
        if wire_digest is not None: wire_digest.update(footer)

class Index:
    def __init__(self,db,cache=64,page_kib=128,disk_bytes=MAX_DISK):
        cap(integer(cache,0,4096) and integer(page_kib,16,8192) and integer(disk_bytes,65536,MAX_DISK),'index resource contract')
        self.db=sqlite3.connect(db,cached_statements=16); self.db.execute('PRAGMA page_size=4096'); self.db.execute('PRAGMA journal_mode=OFF'); self.db.execute('PRAGMA synchronous=OFF'); self.db.execute('PRAGMA temp_store=FILE'); self.db.execute(f'PRAGMA cache_size=-{page_kib}'); self.db.execute(f'PRAGMA max_page_count={disk_bytes//4096}')
        self.db.executescript('''CREATE TABLE terms(i INTEGER PRIMARY KEY, data BLOB UNIQUE, size INTEGER, depth INTEGER, ambient INTEGER);
        CREATE TABLE contexts(i INTEGER PRIMARY KEY, data BLOB UNIQUE);
        CREATE TABLE templates(i INTEGER PRIMARY KEY, data BLOB UNIQUE);
        CREATE TABLE groups(i INTEGER PRIMARY KEY, data BLOB, count INTEGER);
        CREATE TABLE occurrences(g INTEGER, i INTEGER, tid INTEGER, last INTEGER, PRIMARY KEY(g,i)) WITHOUT ROWID;''')
        self.term_count=self.context_count=self.template_count=self.group_count=self.row_count=0
        self.expanded=0; self.term_reads=0; self.template_reads=0; self.context_reads=0; self.meta_reads=0
        self.get=functools.lru_cache(maxsize=cache)(self._get); self.raw_template=functools.lru_cache(maxsize=cache)(self._raw_template); self.context=functools.lru_cache(maxsize=cache)(self._context); self.sizes=Sizes(self); self.cache=cache
    def close(self):
        self.get.cache_clear(); self.raw_template.cache_clear(); self.context.cache_clear(); self.db.close()
    def one(self,sql,args):
        with closing(self.db.execute(sql,args)) as cursor:
            row=cursor.fetchone()
        need(row is not None,'missing index row'); return row
    def add_term(self,row):
        i=self.term_count; cap(i<r.MAX_TERMS,'term count'); need(type(row) is list and len(row) in (2,3) and type(row[0]) is str,'term shape'); k=row[0]
        if k in ('s','v'):
            need(len(row)==2 and integer(row[1],0,10000 if k=='s' else 9999),'sort or index'); size=depth=1; ambient=0 if k=='s' else row[1]+1
        elif k=='c':
            need(len(row)==2 and type(row[1]) is str and len(row[1])<=256 and s.valid_name(row[1]),'constant name'); size=depth=1; ambient=0
        elif k in ('p','l','a'):
            need(len(row)==3 and all(integer(j,0,i-1) for j in row[1:]),'forward term index'); a,b=(self.meta(j) for j in row[1:]); size=1+a[0]+b[0]; depth=1+max(a[1],b[1]); ambient=max(a[2],max(0,b[2]-(k!='a')))
        else: raise r.Failure('unknown term')
        self.expanded+=size; cap(size<=r.MAX_EXPANDED and depth<=r.MAX_DEPTH and self.expanded<=r.MAX_WORK*10,'term expansion')
        self.db.execute('INSERT INTO terms VALUES(?,?,?,?,?)',(i,canon(row),size,depth,ambient)); self.term_count+=1
    def meta(self,i):
        need(integer(i,0,self.term_count-1),'term index'); self.meta_reads+=1; return self.one('SELECT size,depth,ambient FROM terms WHERE i=?',(i,))
    def raw_term(self,i):
        need(integer(i,0,self.term_count-1),'term index'); self.term_reads+=1; return json.loads(self.one('SELECT data FROM terms WHERE i=?',(i,))[0])
    def _get(self,i):
        row=self.raw_term(i); return (row[0],self.get(row[1]),self.get(row[2])) if row[0] in ('p','l','a') else tuple(row)
    def term_id(self,t):
        row=[t[0],self.term_id(t[1]),self.term_id(t[2])] if t[0] in ('p','l','a') else list(t)
        return self.one('SELECT i FROM terms WHERE data=?',(canon(row),))[0]
    def _context(self,i):
        need(integer(i,0,self.context_count-1),'context index'); self.context_reads+=1; return json.loads(self.one('SELECT data FROM contexts WHERE i=?',(i,))[0])
    def _raw_template(self,i):
        need(integer(i,0,self.template_count-1),'template index'); self.template_reads+=1; return json.loads(self.one('SELECT data FROM templates WHERE i=?',(i,))[0])
    def row(self,tid):
        op,g,a,b,ps,args=self.raw_template(tid); return [RULES[op],self.context(g),a,b,ps,args]
    def group(self,j):
        data,count=self.one('SELECT data,count FROM groups WHERE i=?',(j,)); return json.loads(data),count
    def records(self,j):
        with closing(self.db.execute('SELECT i,tid,last FROM occurrences WHERE g=? ORDER BY i',(j,))) as cursor:
            for i,tid,last in cursor: yield i,self.row(tid),last
    def load(self,path):
        phase=-1; group=-1; offset=0; count=0; head=None
        wire_digest=hashlib.sha256()
        with closing(read_records(path,wire_digest)) as records:
            for obj in records:
                need(type(obj) is list and obj and type(obj[0]) is str,'record shape'); tag=obj[0]; order={'h':0,'t':1,'c':2,'r':3,'g':4,'p':4,'e':5}; need(tag in order and order[tag]>=phase,'record order'); phase=order[tag]
                if tag=='h':
                    need(head is None and len(obj)==2,'header'); head=obj[1]; r.exact_keys(head,['version','contract','parent_sha256','selected_sha256','targets']); need(head['version']==r.VERSION and head['contract']==r.contract(),'frozen refinement contract')
                elif tag=='t': need(len(obj)==2,'term record'); self.add_term(obj[1])
                elif tag=='c':
                    need(len(obj)==2 and type(obj[1]) is list,'context record'); g=obj[1]; cap(len(g)<=r.MAX_DEPTH and self.context_count<r.MAX_ROWS,'context limit'); need(all(integer(i,0,self.term_count-1) for i in g),'context term'); self.db.execute('INSERT INTO contexts VALUES(?,?)',(self.context_count,canon(g))); self.context_count+=1
                elif tag=='r':
                    need(len(obj)==2 and type(obj[1]) is list and len(obj[1])==6,'template shape'); op,g,a,b,ps,args=obj[1]; cap(self.template_count<r.MAX_ROWS,'template limit'); need(integer(op,0,len(RULES)-1) and integer(g,0,self.context_count-1) and all(integer(i,0,self.term_count-1) for i in (a,b)),'template indices'); need(type(ps) is list and type(args) is list and (len(ps),len(args))==r.ARITIES[RULES[op]],'template arity'); need(all(integer(i,0,r.MAX_ROWS-1) for i in ps),'premise index'); need(all(type(i) is int for i in args),'parameter type'); self.db.execute('INSERT INTO templates VALUES(?,?)',(self.template_count,canon(obj[1]))); self.template_count+=1
                elif tag=='g':
                    need(offset==count and len(obj)==7,'group coverage'); _,n,k,t,v,roots,count=obj; need(type(n) is str and len(n)<=256 and s.valid_name(n) and k in ('theorem','def') and all(integer(i,0,self.term_count-1) for i in (t,v)),'group binding'); cap(integer(count,1,r.MAX_ROWS) and self.row_count+count<=r.MAX_ROWS and self.group_count<10000,'occurrence limit'); need(type(roots) is list and len(roots)==2 and all(integer(i,0,count-1) for i in roots),'group roots'); group+=1; self.group_count+=1; self.row_count+=count; offset=0; self.db.execute('INSERT INTO groups VALUES(?,?,?)',(group,canon([n,k,t,v,roots]),count))
                elif tag=='p':
                    need(group>=0 and len(obj)==2 and type(obj[1]) is list and 1<=len(obj[1])<=64 and offset+len(obj[1])<=count,'occurrence chunk')
                    for tid in obj[1]:
                        row=self.raw_template(tid); ps=row[4]; need(all(p<offset for p in ps),'forward or cyclic premise'); self.db.execute('INSERT INTO occurrences VALUES(?,?,?,?)',(group,offset,tid,offset)); self.db.executemany('UPDATE occurrences SET last=? WHERE g=? AND i=?',((offset,group,p) for p in ps)); offset+=1
                else:
                    need(obj==['e'] and offset==count and head is not None and self.term_count>0 and self.group_count>0,'incomplete stream')
        # Roots live through admission, not just the last rule use.
        for j in range(self.group_count):
            data,count=self.group(j); self.db.executemany('UPDATE occurrences SET last=? WHERE g=? AND i=?',((count,j,i) for i in data[4]))
        self.db.commit(); self.head=head; self.wire_sha256=wire_digest.hexdigest(); return head
    def disk_bytes(self): return self.one('PRAGMA page_count',())[0]*self.one('PRAGMA page_size',())[0]

class Sizes:
    def __init__(self,idx): self.idx=idx
    def __getitem__(self,i): return self.idx.meta(i)[0]

class Premises:
    """A local prefix only. Evicted judgments reconstruct from validated row data.
    No proof search or replay is skipped; never access a row before validation.
    """
    def __init__(self,idx,group,capacity): self.idx=idx; self.group=group; self.capacity=capacity; self.n=0; self.cache=collections.OrderedDict(); self.hits=0; self.reloads=0; self.evictions=0; self.peak=0; self.expired=0
    def __len__(self): return self.n
    def __getitem__(self,i):
        need(integer(i,0,self.n-1),'unvalidated premise')
        if i in self.cache:
            self.hits+=1; value,last=self.cache.pop(i); self.cache[i]=(value,last); return value
        self.reloads+=1; tid,last=self.idx.one('SELECT tid,last FROM occurrences WHERE g=? AND i=?',(self.group,i)); need(last>=self.n,'expired premise requested'); rule,g,a,b,ps,args=self.idx.row(tid); t=self.idx.get; kind='type' if rule in r.TYPING else 'conv' if rule in r.CONVERSION else 'op'; args=(t(args[0]),*args[1:]) if rule=='subst' else tuple(args); v=(kind,tuple(t(x) for x in g),t(a),t(b),rule,args); self.keep(i,v,last); return v
    def keep(self,i,v,last):
        if self.capacity:
            self.cache[i]=(v,last)
            if len(self.cache)>self.capacity: self.cache.popitem(last=False); self.evictions+=1
            self.peak=max(self.peak,len(self.cache))
    def append(self,value):
        # record() reached append only after checking the rule.
        i=self.n; last=self.idx.one('SELECT last FROM occurrences WHERE g=? AND i=?',(self.group,i))[0]
        self.n+=1
        for j,(_,end) in list(self.cache.items()):
            if end<self.n: del self.cache[j]; self.expired+=1
        if last>=self.n: self.keep(i,value,last)

class BoundedScope(dict):
    def __init__(self,limit): super().__init__(); self.limit=limit
    def __setitem__(self,k,v):
        if not self.limit: return
        if len(self)>=self.limit and k not in self: self.pop(next(iter(self)))
        super().__setitem__(k,v)

class StreamReplay(r.Replay):
    def scoped(self,t,n):
        if t not in self.scope_cache:
            depth=r.model.need_depth(t); self.scope_cache[t]=depth; return depth<=n
        return self.scope_cache[t]<=n

def replay_index(parent,idx,targets=(),limit=r.MAX_WORK,capacity=32,dual=False):
    cap(integer(limit,1,r.MAX_WORK) and integer(capacity,0,4096),'replay resource contract'); head=idx.head; need(head['parent_sha256']==r.sha(parent) and head['targets']==list(targets),'request binding'); entries=r.selected(parent,targets); need(len(entries)==idx.group_count,'declaration coverage'); env={}; rules={}; work=0; totals=collections.Counter(); peak=0; live_peak=0
    for j,(en,d) in enumerate(entries):
        (n,k,ti,vi,roots),count=idx.group(j); need(n==en and k==d.kind and idx.get(ti)==d.typ and idx.get(vi)==d.value,'group binding')
        rr=StreamReplay(idx,env,max(1,limit-work)); rr.rows=Premises(idx,j,capacity); rr.scope_cache=BoundedScope(idx.cache)
        # Exact interval liveness using a disk query for each step is unnecessary:
        # count expiry events in a disk-backed index, with one forward cursor.
        # Close both cursors on every exit, including exceptions with live tracebacks.
        # SQLite may defer connection destruction while a cursor has a pending statement.
        with closing(idx.db.execute('SELECT last,count(*) FROM occurrences WHERE g=? GROUP BY last ORDER BY last',(j,))) as end_counts, closing(idx.records(j)) as records:
            exp=next(end_counts,None); live=0
            for i,row,last in records:
                rr.record(row); rules[row[0]]=rules.get(row[0],0)+1; live+=1; live_peak=max(live_peak,live)
                if exp and exp[0]==i: live-=exp[1]; exp=next(end_counts,None)
        st,val=[rr.rows[i] for i in roots]; need(st[:3]==('type',(),d.typ) and st[3][0]=='s' and (k!='theorem' or st[3]==('s',0)),'statement typing root'); need(val[:4]==('type',(),d.value,d.typ),'body typing root'); need(s.valid_name(n) and not s.reserved_primitive(n) and n not in env,'declaration name'); env[n]=d
        work+=rr.work; cap(work<=limit,'aggregate replay work'); peak=max(peak,rr.rows.peak); totals.update({x:getattr(rr.rows,x) for x in ('hits','reloads','evictions','expired')})
    cert=dag.encode(env); need(r.sha(cert)==head['selected_sha256'],'selected certificate mismatch'); k=s.Kernel(); o=oracle.Oracle()
    if dual:
        for n,d in entries: k.add(n,d); o.add(n,d)
    else: k.env=env
    fps={n:s.statement_digest(k,n) for n,d in entries if d.kind=='theorem'}
    return {'version':VERSION,'stream_sha256':idx.wire_sha256,'stream_implementation_sha256':file_sha(__file__),'local_derivation_replay':'ACCEPT','native_formal_replay':'UNVERIFIED','python_implementation_soundness':'UNPROVEN','external_meaning':'UNVERIFIED','parent_sha256':head['parent_sha256'],'selected_sha256':head['selected_sha256'],'contract_sha256':r.sha(canon(head['contract'])),'declarations':len(entries),'theorems':len(fps),'fingerprints':fps,'rows':idx.row_count,'unique_terms':idx.term_count,'unique_contexts':idx.context_count,'unique_templates':idx.template_count,'replay_work':work,'rules':rules,'kernel_work':k.total_steps if dual else None,'oracle_work':o.steps if dual else None,'dual_check':dual,'premise_cache_peak':peak,'syntactic_live_peak':live_peak,'premise_cache':dict(totals),'term_record_reads':idx.term_reads,'template_record_reads':idx.template_reads,'context_record_reads':idx.context_reads,'metadata_reads':idx.meta_reads,'index_bytes':idx.disk_bytes()}

def open_index(path,db,cache=64,page_kib=128,disk_bytes=MAX_DISK):
    idx=Index(db,cache,page_kib,disk_bytes)
    try: idx.load(path); return idx
    except BaseException: idx.close(); raise

def atomic_stream(path,fn):
    path=Path(path); need(not path.exists(),'output exists'); fd,temp=tempfile.mkstemp(prefix='.seedlean072_',dir=path.parent)
    try:
        with os.fdopen(fd,'wb') as f: result=fn(f)
        # No intentional overwrite. Hardlink publication also avoids check/rename races.
        os.link(temp,path); return result
    finally: os.unlink(temp)

def pack(parent,trace,path,targets=()):
    r.verify(parent,trace,targets,dual=False)
    return atomic_stream(path,lambda f:write_records(rows_for(trace),f))

def verify(parent,path,targets=(),limit=r.MAX_WORK,capacity=32,cache=64,page_kib=128,disk_bytes=MAX_DISK,dual=False):
    with tempfile.TemporaryDirectory(prefix='seedlean072_') as td:
        idx=open_index(path,Path(td)/'proof.db',cache,page_kib,disk_bytes)
        try: return replay_index(parent,idx,targets,limit,capacity,dual)
        finally: idx.close()

def render_index(idx,out,source_limit=r.MAX_FILE):
    """Write the exact v0.7.1 Lean source incrementally (no full source buffer).
    Only called after replay succeeds. Lean's own memory is not bounded here.
    """
    cap(integer(source_limit,1,r.MAX_FILE),'source contract')
    digest=hashlib.sha256(); written=0; first=True
    def put(b):
        nonlocal written
        written+=len(b); cap(written<=source_limit,'Lean source budget'); digest.update(b); out.write(b)
    def emit(line):
        nonlocal first
        if not first: put(b'\n')
        first=False; put(line.encode('utf8'))
    def emit_many(lines):
        for line in lines: emit(line)
    with open(H/'SeedLean07_FormalAudit_v2.lean','rb') as f:
        for block in iter(lambda:f.read(16384),b''): put(block)
    T=lambda i:f'rt{i}'; tt=lambda t:T(idx.term_id(t)); q=lambda n:json.dumps(n,ensure_ascii=True)
    def const(n):
        if n in ('Nat','Nat.zero','Nat.succ'): return {'Nat':'.nat','Nat.zero':'.zero','Nat.succ':'.succ'}[n]
        if s.primitive(n): return f'(.natRec {n.rsplit(".",1)[1]})'
        return f'(.user {q(n)})'
    def ctx(g): return '['+', '.join(T(i) for i in g)+']'
    emit_many(['','namespace SeedLeanFormal','namespace Refinement071','set_option maxHeartbeats 8000000','set_option maxRecDepth 8192','set_option linter.unusedVariables false',''])
    for i in range(idx.term_count):
        row=idx.raw_term(i)
        k=row[0]
        if k in ('s','v'): v=f'.{"sort" if k=="s" else "var"} {row[1]}'
        elif k=='c': v=f'.cn {const(row[1])}'
        else: v=f'.{{}} {T(row[1])} {T(row[2])}'.format({'a':'app','p':'pi','l':'lam'}[k])
        emit(f'abbrev {T(i)} : Term := {v}')
    emit_many(['abbrev re0 : Env := []','theorem checked0 : CheckedEnv re0 := CheckedEnv.empty'])
    env={}; decl_ids={}; audits=[]
    for j in range(idx.group_count):
        (n,k,ti,vi,roots),count=idx.group(j)
        e=f're{j}'; decl=f'rd{j}'; emit(f'abbrev {decl} : Decl := ⟨.{"thm" if k=="theorem" else "defn"}, {T(ti)}, {T(vi)}⟩')
        with closing(idx.records(j)) as records:
            for i,(rule,gi,ai,bi,ps,args),_ in records:
                a,b=idx.get(ai),idx.get(bi); g=ctx(gi); A,B=T(ai),T(bi); hs=[f'rp{j}_{x}' for x in ps]; name=f'rp{j}_{i}'
                if rule in r.TYPING: typ=f'HasType {e} {g} {A} {B}'; pref='HasType.'
                elif rule in r.CONVERSION: typ=f'Conv {e} {A} {B}'; pref='Conv.'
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
                else: raise r.Failure('unknown source rule')
                # Use explicit equality transport for the three rules whose result is
                # computed by substitution/lifting, so their certificates are consumed.
                if rule=='var': body=f'Eq.mp (congrArg (fun v => HasType {e} {g} {A} v) {hs[0]}) ({body})'
                elif rule=='app': body=f'Eq.mp (congrArg (fun v => HasType {e} {g} {A} v) {hs[2]}) ({body})'
                elif rule=='beta': body=f'Eq.mp (congrArg (fun v => Conv {e} {A} v) {hs[0]}) ({body})'
                emit(f'theorem {name} : {typ} := {body}')
        st,val=roots; root_st=f'rp{j}_{st}'; root_val=f'rp{j}_{val}'; u=idx.get(idx.row(idx.one('SELECT tid FROM occurrences WHERE g=? AND i=?',(j,st))[0])[3])[1]
        kindproof='fun _ => rfl' if u==0 else '(by intro h; cases h)'
        emit(f'theorem admitted{j} : Admissible {e} {q(n)} {decl} :=\n  ⟨(by first | rfl | decide), typing_term_scope {e} [] {T(ti)} (.sort {u}) {root_st},\n    typing_term_scope {e} [] {T(vi)} {T(ti)} {root_val},\n    ⟨{u}, {root_st}, {kindproof}⟩, {root_val}⟩')
        emit(f'abbrev re{j+1} : Env := ({q(n)}, {decl}) :: {e}')
        emit(f'theorem checked{j+1} : CheckedEnv re{j+1} := CheckedEnv.push (e := {e}) (n := {q(n)}) (d := {decl}) checked{j} admitted{j}')
        audits.append(f'admitted{j}'); decl_ids[n]=j
    emit_many([f'theorem complete : CheckedEnv re{idx.group_count} := checked{idx.group_count}','end Refinement071','end SeedLeanFormal'])
    audits.append('complete')
    emit_many(f'#print axioms SeedLeanFormal.Refinement071.{name}' for name in audits)
    emit_many(['#eval IO.println "SEEDLEAN071_REFINEMENT_COMPLETE"',''])
    return {"source_bytes":written,"source_sha256":digest.hexdigest(),"audits":audits}

def source(parent,path,out,targets=(),limit=r.MAX_WORK,capacity=32,cache=64,page_kib=128,disk_bytes=MAX_DISK,source_limit=r.MAX_FILE):
    with tempfile.TemporaryDirectory(prefix='seedlean072_') as td:
        idx=open_index(path,Path(td)/'proof.db',cache,page_kib,disk_bytes)
        try:
            report=replay_index(parent,idx,targets,limit,capacity)
            info=atomic_stream(out,lambda f:render_index(idx,f,source_limit)); report.update(info); return report
        finally: idx.close()

def file_sha(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for b in iter(lambda:f.read(16384),b''): h.update(b)
    return h.hexdigest()

def native(parent,path,targets=(),timeout=420,exe='lean',**kw):
    cap(integer(timeout,1,3600),'timeout contract'); exe=shutil.which(exe)
    if not exe: raise r.Abstain('Lean unavailable; native refinement UNVERIFIED')
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='seedlean072_native_') as td:
        p=Path(td)/'RefinementAudit.lean'; report=source(parent,path,p,targets,**kw)
        try:
            rc,o,e=direct.process(exe,['--version'],timeout,td); version=o.decode('utf8','replace').strip(); cap(rc==0 and version.startswith('Lean (version 4.36.0,'),'Lean 4.36.0 required')
            rc,o,e=direct.process(exe,[str(p)],timeout,td)
        except direct.Abstain as ex: raise r.Abstain(str(ex)) from ex
        amap=r.native_log(rc,o,e,report['audits'])
    report.update({'native_formal_replay':'ACCEPT','lean_version':version,'axioms':amap,'stdout_sha256':r.sha(o),'stderr_sha256':r.sha(e),'elapsed_s':time.monotonic()-start,'stream_implementation_sha256':file_sha(__file__)})
    return report

def main(argv=None):
    for stream in (sys.stdout,sys.stderr):
        if hasattr(stream,'reconfigure'): stream.reconfigure(encoding='utf8',errors='backslashreplace')
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION); sub=p.add_subparsers(dest='cmd',required=True)
    for name in ('pack','verify','lean-source','native'):
        a=sub.add_parser(name); a.add_argument('certificate'); a.add_argument('trace'); a.add_argument('--target',action='append',default=[])
        if name in ('pack','lean-source'): a.add_argument('-o',required=True)
        if name!='pack':
            a.add_argument('--work',type=int,default=r.MAX_WORK); a.add_argument('--premise-cache',type=int,default=32); a.add_argument('--term-cache',type=int,default=64); a.add_argument('--page-kib',type=int,default=128); a.add_argument('--max-disk-bytes',type=int,default=MAX_DISK)
        if name=='verify': a.add_argument('--dual',action='store_true')
        if name in ('lean-source','native'): a.add_argument('--max-source-bytes',type=int,default=r.MAX_FILE)
        if name=='native': a.add_argument('--timeout',type=int,default=420); a.add_argument('--lean-exe',default='lean'); a.add_argument('--receipt')
    a=p.parse_args(argv)
    try:
        parent=r.read(a.certificate)
        if a.cmd=='pack':
            pack(parent,r.decode(r.read(a.trace)),a.o,a.target); report={'packed_bytes':Path(a.o).stat().st_size,'native_formal_replay':'UNVERIFIED'}
        else:
            kw=dict(limit=a.work,capacity=a.premise_cache,cache=a.term_cache,page_kib=a.page_kib,disk_bytes=a.max_disk_bytes)
            if a.cmd=='verify': report=verify(parent,a.trace,a.target,dual=a.dual,**kw)
            elif a.cmd=='lean-source': report=source(parent,a.trace,a.o,a.target,source_limit=a.max_source_bytes,**kw)
            else:
                if a.receipt: need(not Path(a.receipt).exists(),'receipt exists')
                report=native(parent,a.trace,a.target,a.timeout,a.lean_exe,source_limit=a.max_source_bytes,**kw)
                if a.receipt: atomic_stream(a.receipt,lambda f:f.write(canon(report)+b'\n'))
        print(json.dumps(report,sort_keys=True)); return 0
    except (r.Abstain,RecursionError,MemoryError) as e: print('ABSTAIN:',e); return 2
    except sqlite3.Error as e:
        if getattr(e,'sqlite_errorcode',None) in (sqlite3.SQLITE_FULL,sqlite3.SQLITE_NOMEM): print('ABSTAIN: disk or SQLite resource limit',e); return 2
        print('REJECT: index error:',e); return 1
    except s.Reject as e:
        if 'budget exhausted' in str(e): print('ABSTAIN:',e); return 2
        print('REJECT:',e); return 1
    except (r.Failure,ValueError,OSError,KeyError,IndexError,TypeError,r.model.ModelError) as e: print('REJECT:',e); return 1
if __name__=='__main__': sys.exit(main())
