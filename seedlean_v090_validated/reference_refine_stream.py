"""Small independent full-buffer SRX v2 reference reader (testing, not low-memory).
No production decoder, SQLite index, term expansion or replay code imported.
The output is the exact old v0.7.1 trace object for valid encoder outputs.
"""
import hashlib, json, zlib
RULES=('app','beta','coerce','cong','const','delta','iota0','iotaS','lam','lift','pi','refl','sort','subst','symm','trans','var')
ARITIES=((3,0),(1,0),(3,0),(2,0),(0,0),(0,0),(0,0),(0,0),(2,0),(0,3),(2,0),(0,0),(0,0),(0,3),(1,0),(2,0),(1,0))
def decode(blob):
    if len(blob)>8*1024*1024 or blob[:4]!=b'SRX\x02': raise ValueError('header')
    z=zlib.decompressobj(); data=z.decompress(blob[4:-32],32*1024*1024+1)
    if len(data)>32*1024*1024 or not z.eof or z.unused_data or z.unconsumed_tail or hashlib.sha256(data).digest()!=blob[-32:]: raise ValueError('integrity')
    pos=0; head=None; terms=[]; contexts=[]; templates=[]; groups=[]; expected=0; end=False
    def read_u(buf,p):
        value=0; scale=1
        for j in range(5):
            if p>=len(buf): raise ValueError('short integer')
            v=buf[p]; p+=1; value+=(v%128)*scale
            if v<128:
                if value>=2**31 or (j and not v): raise ValueError('integer encoding')
                return value,p
            scale*=128
        raise ValueError('integer overflow')
    while pos<len(data):
        size,pos=read_u(data,pos); rec=data[pos:pos+size]; pos+=size
        if not rec or len(rec)!=size or size>256*1024 or end: raise ValueError('record')
        t=rec[0]; p=1
        def u():
            nonlocal p
            n,p=read_u(rec,p); return n
        def text():
            nonlocal p
            n=u(); b=rec[p:p+n]; p+=n
            if len(b)!=n: raise ValueError('text')
            return b.decode('utf8')
        if t==0:
            if head is not None: raise ValueError('header repeated')
            head=json.loads(rec[1:]); p=len(rec)
        elif t==1:
            k='svcpla'[u()]; row=[k,text() if k=='c' else u()]
            if k in 'pla': row.append(u())
            terms.append(row)
        elif t==2: contexts.append([u() for _ in range(u())])
        elif t==3:
            k,g,a,b=u(),u(),u(),u(); np,na=ARITIES[k]; templates.append([RULES[k],contexts[g],a,b,[u() for _ in range(np)],[u() for _ in range(na)]])
        elif t==4:
            if groups and len(groups[-1][-1])!=expected: raise ValueError('group count')
            n=text(); k=u(); a,b=u(),u(); roots=[u(),u()]; expected=u(); groups.append([n,('def','theorem')[k],a,b,roots,[]])
        elif t==5:
            prev=0
            for _ in range(u()):
                d=u(); prev+=(-1-d)//2 if d%2 else d//2
                if not 0<=prev<len(templates): raise ValueError('template index')
                groups[-1][-1].append(templates[prev])
        elif t==6:
            if not groups or len(groups[-1][-1])!=expected: raise ValueError('group count')
            end=True
        else: raise ValueError('tag')
        if p!=len(rec): raise ValueError('trailing record bytes')
    if not end or head is None: raise ValueError('missing end')
    return {**head,'terms':terms,'groups':groups}
