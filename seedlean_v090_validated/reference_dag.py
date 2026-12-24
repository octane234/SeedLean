"""Independent wire-format oracle for bounded test fixtures.
Does not use the production DAG reader, pool, serializer, or address code.
Not a hardened untrusted-input reader. Uses the same mathematical kernel.
"""
from io import BytesIO
from hashlib import sha256
import seedlean as kernel

def read_fixture(blob):
    assert sha256(blob[:-32]).digest()==blob[-32:]
    f=BytesIO(blob[:-32]); assert f.read(4)==b'SLD\x03'
    assert f.read(32)==sha256(('SeedLean DAG v1; kernel 0.2; '+kernel.NAT_PROFILE).encode()).digest()
    def b(): return ord(f.read(1))
    def integer():
        digits=[]
        while True:
            v=b(); digits.append(v%128)
            if v<128: break
            assert len(digits)<5
        assert len(digits)==1 or digits[-1]
        return sum(v*128**i for i,v in enumerate(digits))
    def name(): return f.read(integer()).decode('ascii')
    table=[]
    for i in range(integer()):
        tag='sv cpla'.replace(' ','')[b()]
        if tag=='c': table.append((tag,name()))
        elif tag in 'sv': table.append((tag,integer()))
        else:
            left,right=integer(),integer(); assert left<i and right<i
            table.append((tag,left,right))
    def expand(i):
        t=table[i]
        if t[0] in 'pla': return (t[0],expand(t[1]),expand(t[2]))
        return tuple(list(t)) # fresh leaf, no sharing
    entries=[]
    for _ in range(integer()):
        kind=('def','theorem')[b()]; n=name(); t,v=integer(),integer()
        entries.append((n,kernel.Decl(kind,expand(t),expand(v))))
    assert f.read()==b''
    return entries
