"""Independent fixture parser for the compact source data rows (not a Lean parser).
Reads actual serialized constructor data; compares it to a separate DAG decoder.
Does not use the production translator or dictionary. Not a hardened input reader.
"""
import re
from reference_dag import read_fixture
from seedlean import Decl

def parse_shared_fixture(source):
    text=source.decode('utf8'); table=[]; entries=[]
    def name(x,us):
        if x=='Nat.rec':
            assert len(us)==1; return 'Nat.rec.'+str(us[0])
        assert not us
        if x in ('Nat','Nat.zero','Nat.succ'): return x
        assert re.fullmatch(r'SeedLean06\.d_(?:[a-f0-9]{2})+',x)
        return bytes.fromhex(x.split('d_',1)[1]).decode('ascii')
    nodes=re.findall(r'^private def slNodes(\d+) : Array SLNode := #\[\n(.*?)^\]$',text,re.M|re.S)
    for j,(idx,chunk) in enumerate(nodes):
        assert int(idx)==j
        for row in chunk.splitlines():
            row=row.strip().removesuffix(',')
            m=re.fullmatch(r'\.([sv]) (\d+)',row)
            if m: table.append((m[1],int(m[2]))); continue
            m=re.fullmatch(r'\.([alp]) (\d+) (\d+)',row)
            if m:
                a,b=map(int,m.groups()[1:]); assert a<len(table) and b<len(table)
                table.append((m[1],table[a],table[b])); continue
            m=re.fullmatch(r'\.c `([A-Za-z0-9_.]+) \[([0-9, ]*)\]',row); assert m,row
            us=[] if not m[2] else [int(x.strip()) for x in m[2].split(',')]
            table.append(('c',name(m[1],us)))
    decls=re.findall(r'^private def slDecls(\d+) : Array \(Name × Bool × Nat × Nat\) := #\[\n(.*?)^\]$',text,re.M|re.S)
    for j,(idx,chunk) in enumerate(decls):
        assert int(idx)==j
        for row in chunk.splitlines():
            m=re.fullmatch(r'\(`([A-Za-z0-9_.]+), (true|false), (\d+), (\d+)\)',row.strip().removesuffix(',')); assert m,row
            t,v=int(m[3]),int(m[4]); assert t<len(table) and v<len(table)
            entries.append((name(m[1],[]),Decl('theorem' if m[2]=='true' else 'def',table[t],table[v])))
    assert re.findall(r'^  es ← slBuild es slNodes(\d+)$',text,re.M)==[str(i) for i in range(len(nodes))]
    assert re.findall(r'^  kenv ← slAdmitRows kenv es slDecls(\d+)$',text,re.M)==[str(i) for i in range(len(decls))]
    assert f'if es.size != {len(table)} then' in text
    return entries,len(table)

def compare(source,certificate):
    entries,count=parse_shared_fixture(source)
    assert entries==read_fixture(certificate),'source data and reference certificate differ'
    return count
