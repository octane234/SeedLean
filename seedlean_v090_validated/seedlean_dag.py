#!/usr/bin/env python3
"""SeedLean 0.3: canonical DAG certificates around the unchanged 0.2 kernel."""
import argparse
import hashlib
import os
import sys
import tempfile
from pathlib import Path
import seedlean as s

VERSION = '0.3.0'
MAGIC = b'SLD\x03'
PROFILE = hashlib.sha256(b'SeedLean DAG v1; kernel 0.2; '+s.NAT_PROFILE.encode('ascii')).digest()
HEADER = MAGIC + PROFILE
MAX_BYTES = 8 * 1024 * 1024
MAX_NODES = 100_000
MAX_DECLS = 10_000
MAX_NAME = 1024
MAX_DEPTH = 150
MAX_EXPANDED = 250_000 # per declaration, both terms
MAX_TOTAL = 2_000_000
TAGS = ('s','v','c','p','l','a')
Reject = s.Reject

def sha(b): return hashlib.sha256(b).digest()

def need(ok, msg):
    if not ok: raise Reject(msg)

def uint(n):
    need(type(n) is int and 0 <= n <= 0xffffffff, 'integer out of range')
    out=bytearray()
    while n >= 128:
        out.append((n & 127)|128); n >>= 7
    out.append(n)
    return bytes(out)

def name_bytes(n):
    need(s.valid_name(n), 'invalid name')
    b=n.encode('ascii'); need(len(b)<=MAX_NAME,'name too long')
    return uint(len(b))+b

def record_bytes(r):
    tag=r[0]; out=bytes([TAGS.index(tag)])
    if tag=='c': return out+name_bytes(r[1])
    return out+b''.join(uint(x) for x in r[1:])

def address(r, hashes, digest=sha):
    # Hash semantics, not local table offsets. Open terms are syntax only;
    # their validity remains binder-context dependent.
    if r[0] in ('p','l','a'):
        b=bytes([TAGS.index(r[0])])+hashes[r[1]]+hashes[r[2]]
    else: b=record_bytes(r)
    h=digest(b'SeedLean/node/v1\0'+b)
    need(type(h) is bytes and len(h)==32,'invalid address function')
    return h

class Pool:
    def __init__(self, digest=sha):
        self.records=[]; self.hashes=[]; self.sizes=[]; self.depths=[]
        self.by_hash={}; self.digest=digest
    def intern(self,r,unique=False):
        h=address(r,self.hashes,self.digest)
        if h in self.by_hash:
            i=self.by_hash[h]
            need(self.records[i]==r,'content address collision')
            need(not unique,'duplicate DAG node')
            return i
        need(len(self.records)<MAX_NODES,'node limit')
        if r[0] in ('p','l','a'):
            a,b=r[1:]; size=1+self.sizes[a]+self.sizes[b]; depth=1+max(self.depths[a],self.depths[b])
        else: size=depth=1
        need(size<=MAX_EXPANDED and depth<=MAX_DEPTH,'expanded term/depth limit')
        i=len(self.records); self.by_hash[h]=i
        self.records.append(r); self.hashes.append(h); self.sizes.append(size); self.depths.append(depth)
        return i
    def term(self,t):
        tag=t[0]
        if tag in ('p','l','a'): r=(tag,self.term(t[1]),self.term(t[2]))
        else: r=t
        return self.intern(r)

class Reader:
    def __init__(self,b): self.b=b; self.i=0
    def read(self,n):
        need(n>=0 and self.i+n<=len(self.b),'truncated certificate')
        b=self.b[self.i:self.i+n]; self.i+=n; return b
    def byte(self): return self.read(1)[0]
    def uint(self):
        n=0
        for j in range(5):
            b=self.byte(); n|=(b&127)<<(7*j)
            if b<128:
                need(n<=0xffffffff and (j==0 or b!=0),'noncanonical or overflowing integer')
                return n
        raise Reject('overflowing integer')
    def name(self):
        n=self.uint(); need(n<=MAX_NAME,'name too long')
        x=self.read(n).decode('ascii'); need(s.valid_name(x),'invalid name'); return x

def assemble(records,decls):
    """Wire serializer; accepts raw records for adversarial fixtures too."""
    payload=bytearray(HEADER); payload+=uint(len(records))
    for r in records: payload+=record_bytes(r)
    payload+=uint(len(decls))
    for kind,n,t,v in decls:
        payload+=bytes([kind])+name_bytes(n)+uint(t)+uint(v)
    need(len(payload)+32<=MAX_BYTES,'file size limit')
    return bytes(payload)+sha(payload)

def encode(env):
    pool=Pool(); decls=[]; total=0
    need(0<len(env)<=MAX_DECLS,'declaration limit')
    for n,d in env.items():
        t=pool.term(d.typ); v=pool.term(d.value)
        expanded=pool.sizes[t]+pool.sizes[v]; total+=expanded
        need(expanded<=MAX_EXPANDED and total<=MAX_TOTAL,'expanded declaration limit')
        need(d.kind in ('def','theorem'),'invalid declaration kind')
        decls.append((int(d.kind=='theorem'),n,t,v))
    return assemble(pool.records,decls)

def decode(data, digest=sha):
    """Return ordered raw declarations and structural statistics. NOT a proof check."""
    need(type(data) is bytes and len(HEADER)+34<=len(data)<=MAX_BYTES,'file size limit or truncated header')
    payload, checksum=data[:-32],data[-32:]
    need(sha(payload)==checksum,'checksum mismatch')
    r=Reader(payload); need(r.read(len(HEADER))==HEADER,'unknown format or kernel profile')
    count=r.uint(); need(0<count<=MAX_NODES,'node limit')
    pool=Pool(digest); terms=[]
    for i in range(count):
        tag=r.byte(); need(tag<len(TAGS),'unknown node tag'); tag=TAGS[tag]
        if tag=='c': rec=(tag,r.name()); term=rec
        elif tag in ('s','v'):
            n=r.uint(); need(n<=9999 if tag=='s' else n<MAX_DEPTH,'sort or index limit')
            rec=(tag,n); term=rec
        else:
            a,b=r.uint(),r.uint(); need(a<i and b<i,'forward, cyclic, or invalid node reference')
            rec=(tag,a,b); term=(tag,terms[a],terms[b])
        pool.intern(rec,unique=True); terms.append(term)
    ndecl=r.uint(); need(0<ndecl<=MAX_DECLS,'declaration limit')
    entries=[]; seen_names=set(); roots=[]; total=0
    for _ in range(ndecl):
        kind=r.byte(); need(kind in (0,1),'invalid declaration kind')
        n=r.name(); need(n not in seen_names and not s.reserved_primitive(n),'duplicate or reserved declaration')
        seen_names.add(n); t,v=r.uint(),r.uint(); need(t<count and v<count,'invalid root reference')
        expanded=pool.sizes[t]+pool.sizes[v]; total+=expanded
        need(expanded<=MAX_EXPANDED and total<=MAX_TOTAL,'expanded declaration limit')
        entries.append((n,s.Decl('theorem' if kind else 'def',terms[t],terms[v]))); roots.extend((t,v))
    need(r.i==len(payload),'trailing bytes')
    # Canonical numbering: first encounter postorder over declaration roots,
    # left before right. This also rejects unreachable padding nodes.
    seen=set(); order=[]
    for root in roots:
        todo=[(root,False)]
        while todo:
            i,done=todo.pop()
            if i in seen: continue
            rec=pool.records[i]
            if not done and rec[0] in ('p','l','a'):
                todo.extend(((i,True),(rec[2],False),(rec[1],False)))
            else:
                seen.add(i); order.append(i)
    need(order==list(range(count)),'noncanonical node order or unreachable node')
    return entries, {'unique_nodes':count,'expanded_nodes':total,'max_depth':max(pool.depths),'declarations':ndecl}

def read_dag(path):
    with open(path,'rb') as f:
        size=os.fstat(f.fileno()).st_size
        need(0<size<=MAX_BYTES,'file size limit')
        data=f.read(size+1)
        need(len(data)==size and not f.read(1),'file size changed during read')
    return decode(data)

def admit(entries,steps=500_000):
    k=s.Kernel(steps)
    for n,d in entries: k.add(n,d)
    need(bool(k.env),'empty certificate')
    return k

def load(path,steps=500_000):
    if Path(path).suffix.lower()=='.sld': return admit(read_dag(path)[0],steps)
    return s.load(path,steps)

def pack(k,roots=()):
    names=s.closure(k,roots) if roots else list(k.env)
    need(all(n in k.env for n in roots),'unknown or primitive root')
    env={n:k.env[n] for n in names}
    data=encode(env); q=admit(decode(data)[0],k.steps)
    need(q.env==env,'roundtrip changed declarations')
    for n,d in env.items():
        if d.kind=='theorem': need(s.statement_digest(q,n)==s.statement_digest(k,n),'roundtrip changed statement')
    return data,q

def atomic_write(path,data):
    path=Path(path); tmp=None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as f:
            tmp=Path(f.name); f.write(data)
        os.replace(tmp,path)
    finally:
        if tmp is not None and tmp.exists(): tmp.unlink()

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION)
    p.add_argument('--steps',type=int,default=500_000); subs=p.add_subparsers(dest='cmd',required=True)
    c=subs.add_parser('check'); c.add_argument('file'); c.add_argument('--expect',action='append',default=[])
    c=subs.add_parser('pack'); c.add_argument('file'); c.add_argument('names',nargs='*'); c.add_argument('-o','--output',required=True)
    c=subs.add_parser('inspect'); c.add_argument('file')
    c=subs.add_parser('unpack'); c.add_argument('file'); c.add_argument('-o','--output',required=True)
    a=p.parse_args(argv)
    try:
        need(a.steps>0,'steps must be positive'); k=load(a.file,a.steps)
        if a.cmd in ('pack','unpack'):
            need(Path(a.file).resolve()!=Path(a.output).resolve(),'refusing to overwrite input')
            if a.cmd=='pack':
                need(Path(a.output).suffix.lower()=='.sld','output must end in .sld')
                data,q=pack(k,a.names); atomic_write(a.output,data)
                print(f'PACKED {len(q.env)}/{len(k.env)} declarations; {len(data)} bytes')
            else:
                need(Path(a.output).suffix.lower()=='.sl','output must end in .sl')
                data=s.packed(k,list(k.env)).encode('utf-8')
                # Reparse and admit emitted text before publishing it.
                q=admit((s.declaration(x) for x in s.forms(data.decode().splitlines())),a.steps)
                need(q.env==k.env,'text roundtrip changed declarations'); atomic_write(a.output,data)
                print(f'UNPACKED {len(k.env)} declarations; {len(data)} bytes')
        else:
            if a.cmd=='inspect':
                _,stats=decode(encode(k.env)); print(stats)
            else:
                for pin in a.expect:
                    n,sep,h=pin.partition('='); need(sep and len(h)==64 and s.statement_digest(k,n)==h,'statement digest mismatch: '+n)
            print(f'ACCEPT: {len(k.env)} declarations; {sum(d.kind=="theorem" for d in k.env.values())} theorems; 0 declared axioms; {k.total_steps} work units')
            for n,d in k.env.items():
                if d.kind=='theorem': print(n,s.statement_digest(k,n))
        return 0
    except (Reject,OSError,UnicodeError,ValueError,RecursionError) as e:
        print('REJECT:',str(e) or type(e).__name__,file=sys.stderr); return 1

if __name__=='__main__': sys.exit(main())
