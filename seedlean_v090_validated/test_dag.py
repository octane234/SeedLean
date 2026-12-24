import hashlib
import os
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
import seedlean as s
import seedlean_dag as d
import reference_dag as ref

HERE=Path(__file__).resolve().parent

def checked(source):
    return d.admit(s.declaration(x) for x in s.forms(source.splitlines()))

def resign(payload): return bytes(payload)+hashlib.sha256(payload).digest()

def census(env):
    # Independent enumeration using structural tuple equality, no node hashing algorithm.
    nodes=[]
    def walk(t):
        nodes.append(t)
        if t[0] in ('p','l','a'): walk(t[1]); walk(t[2])
    for x in env.values(): walk(x.typ); walk(x.value)
    return len(set(nodes)),len(nodes)

class DAGTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.k=s.load(HERE/'arithmetic.sl'); cls.blob=d.encode(cls.k.env)
        cls.baseline=dict(line.split() for line in (HERE/'baseline_v02_arithmetic_results.txt').read_text().splitlines()[1:])
    def test_unchanged_kernel(self):
        self.assertEqual(hashlib.sha256((HERE/'seedlean.py').read_bytes()).hexdigest(),'08fd53d765f074ee15b1cec50a1658090c00d80e5cfa5600a79f649333d17eb2')
    def test_all_31_fingerprints(self):
        q=d.admit(d.decode(self.blob)[0]); self.assertEqual(q.env,self.k.env)
        self.assertEqual({n:s.statement_digest(q,n) for n,x in q.env.items() if x.kind=='theorem'},self.baseline)
        self.assertEqual(q.total_steps,self.k.total_steps)
    def test_reference_oracle(self):
        q=d.admit(ref.read_fixture(self.blob)); self.assertEqual(q.env,self.k.env)
        self.assertEqual({n:s.statement_digest(q,n) for n in self.baseline},self.baseline)
    def test_census(self):
        _,stats=d.decode(self.blob)
        self.assertEqual((stats['unique_nodes'],stats['expanded_nodes']),census(self.k.env))
    def test_sharing_by_identity(self):
        entries,_=d.decode(self.blob); seen={}
        def walk(t):
            if t in seen: self.assertIs(seen[t],t); return
            seen[t]=t
            if t[0] in ('p','l','a'): walk(t[1]); walk(t[2])
        for _,x in entries: walk(x.typ); walk(x.value)
    def test_canonical_roundtrip(self): self.assertEqual(d.encode(dict(d.decode(self.blob)[0])),self.blob)
    def test_alpha_canonical(self):
        a=checked('(theorem x (Pi P Prop (Pi h P P)) (lam P Prop (lam h P h)))')
        b=checked('(theorem x (Pi Q Prop (Pi j Q Q)) (lam R Prop (lam i R i)))')
        self.assertEqual(d.encode(a.env),d.encode(b.env))
    def test_all_single_theorem_packs(self):
        for n,h in self.baseline.items():
            with self.subTest(n=n):
                blob,q=d.pack(self.k,[n]); self.assertEqual(s.statement_digest(q,n),h)
                self.assertEqual(q.env,d.admit(ref.read_fixture(blob)).env)
                self.assertEqual(list(q.env),s.closure(self.k,[n]))
    def test_independent_dependency_closure(self):
        def refs(t):
            if t[0]=='c': return {t[1]}
            if t[0] in ('a','p','l'): return refs(t[1]) | refs(t[2])
            return set()
        for root in self.baseline:
            selected={root}
            while True:
                expanded=selected | {r for n in selected for t in (self.k.env[n].typ,self.k.env[n].value) for r in refs(t) if r in self.k.env}
                if expanded==selected: break
                selected=expanded
            _,q=d.pack(self.k,[root]); self.assertEqual(set(q.env),selected)
    def test_wrong_statement_pin_with_valid_proof(self):
        # A new valid claim under the same name must not inherit an old pin.
        k=checked('(theorem identity (Pi P Prop (Pi h P (Pi j P P))) (lam P Prop (lam h P (lam j P h))))')
        q=d.admit(d.decode(d.encode(k.env))[0])
        self.assertNotEqual(s.statement_digest(q,'identity'),self.baseline['identity'])
    def test_multi_root(self):
        blob,q=d.pack(self.k,['add_comm','family_succ','and_swap']); self.assertEqual(list(q.env),s.closure(self.k,['add_comm','family_succ','and_swap']))
        self.assertEqual(blob,d.pack(self.k,['and_swap','family_succ','add_comm','add_comm'])[0])
    def test_unknown_root(self):
        for n in ('Nat','unknown'):
            with self.assertRaises(s.Reject): d.pack(self.k,[n])
    def test_checksum_mutation(self):
        for seed in range(101,110):
            r=random.Random(seed); b=bytearray(self.blob)
            for _ in range(10):
                i=r.randrange(len(b)); b[i]^=1
                with self.assertRaises(s.Reject): d.decode(bytes(b))
                b[i]^=1
    def test_truncation(self):
        for i in (0,4,36,100,len(self.blob)-1):
            with self.assertRaises(s.Reject): d.decode(self.blob[:i])
    def test_trailing_resigned(self):
        with self.assertRaisesRegex(s.Reject,'trailing'): d.decode(resign(self.blob[:-32]+b'\0'))
    def test_wrong_profile_resigned(self):
        p=bytearray(self.blob[:-32]); p[5]^=1
        with self.assertRaisesRegex(s.Reject,'profile'): d.decode(resign(p))
    def test_nonminimal_varint(self):
        b=d.encode(checked('(def z Nat Nat.zero)').env); p=b[:-32]; j=len(d.HEADER)
        with self.assertRaisesRegex(s.Reject,'noncanonical'): d.decode(resign(p[:j]+bytes([p[j]|128,0])+p[j+1:]))
    def test_overflow_varint(self):
        with self.assertRaises(s.Reject): d.decode(resign(d.HEADER+b'\xff'*5+b'\x00'*8))
    def test_unknown_tag(self):
        with self.assertRaisesRegex(s.Reject,'tag'): d.decode(resign(d.HEADER+b'\x01\xff'+b'\x00'*4))
    def test_forward_cycle(self):
        for r in [('a',0,0),('p',1,0)]:
            with self.assertRaisesRegex(s.Reject,'reference'): d.decode(d.assemble([r],[(0,'x',0,0)]))
    def test_duplicate_nodes(self):
        with self.assertRaisesRegex(s.Reject,'duplicate DAG'): d.decode(d.assemble([('s',0),('s',0)],[(0,'x',0,1)]))
    def test_unreachable_node(self):
        with self.assertRaisesRegex(s.Reject,'unreachable'): d.decode(d.assemble([('s',1),('s',0),('s',2)],[(0,'x',0,1)]))
    def test_noncanonical_order(self):
        with self.assertRaisesRegex(s.Reject,'order'): d.decode(d.assemble([('s',0),('s',1)],[(0,'x',1,0)]))
    def test_invalid_kind(self):
        with self.assertRaisesRegex(s.Reject,'kind'): d.decode(d.assemble([('s',1),('s',0)],[(2,'x',0,1)]))
    def test_duplicate_declaration(self):
        with self.assertRaisesRegex(s.Reject,'duplicate'): d.decode(d.assemble([('s',1),('s',0)],[(0,'x',0,1),(0,'x',0,1)]))
    def test_bad_root(self):
        with self.assertRaisesRegex(s.Reject,'root'): d.decode(d.assemble([('s',1)],[(0,'x',0,1)]))
    def test_collision_encoder(self):
        p=d.Pool(lambda _:b'\0'*32); self.assertEqual(p.intern(('s',0)),p.intern(('s',0)))
        with self.assertRaisesRegex(s.Reject,'collision'): p.intern(('s',1))
    def test_collision_decoder(self):
        with self.assertRaisesRegex(s.Reject,'collision'): d.decode(self.blob,digest=lambda _:b'\0'*32)
    def test_bomb(self):
        r=[('s',0)]+[('a',i,i) for i in range(20)]
        with self.assertRaisesRegex(s.Reject,'expanded'): d.decode(d.assemble(r,[(0,'x',20,20)]))
    def test_depth(self):
        r=[('s',0)]+[('a',i,0) for i in range(150)]
        with self.assertRaisesRegex(s.Reject,'depth'): d.decode(d.assemble(r,[(0,'x',150,150)]))
    def test_scope_rechecked_per_occurrence(self):
        # The same variable node is valid under a binder, invalid at top level.
        k=checked('(def i (Pi n Nat Nat) (lam n Nat n))')
        env=dict(k.env); env['bad']=s.Decl('def',s.const('Nat'),s.var(0))
        entries,_=d.decode(d.encode(env))
        with self.assertRaisesRegex(s.Reject,'unbound'): d.admit(entries)
    def test_context_types_not_memoized(self):
        k=checked('(def i (Pi n Nat Nat) (lam n Nat n))')
        env=dict(k.env); env['bad']=s.Decl('def',s.pi(s.sort(0),s.const('Nat')),s.lam(s.sort(0),s.var(0)))
        with self.assertRaises(s.Reject): d.admit(d.decode(d.encode(env))[0])
    def test_forged_proof_valid_checksum(self):
        env=dict(self.k.env); env['bad']=s.Decl('theorem',s.const('False'),s.const('Nat.zero'))
        with self.assertRaises(s.Reject): d.admit(d.decode(d.encode(env))[0])
    def test_missing_dependency(self):
        with self.assertRaises(s.Reject): d.admit(d.decode(d.encode({'add_comm':self.k.env['add_comm']}))[0])
    def test_self_reference(self):
        env={'bad':s.Decl('def',s.const('Nat'),s.const('bad'))}
        with self.assertRaises(s.Reject): d.admit(d.decode(d.encode(env))[0])
    def test_budget(self):
        with self.assertRaisesRegex(s.Reject,'budget'): d.admit(d.decode(self.blob)[0],steps=2)
    def test_seeded_portfolios(self):
        names=list(self.baseline)
        for seed in range(101,110):
            rng=random.Random(seed)
            for _ in range(4):
                roots=rng.sample(names,rng.randrange(1,7)); b,q=d.pack(self.k,roots)
                self.assertEqual(q.env,dict(ref.read_fixture(b)))
                self.assertEqual(census(q.env),tuple(d.decode(b)[1][x] for x in ('unique_nodes','expanded_nodes')))
                for n in roots: self.assertEqual(s.statement_digest(q,n),self.baseline[n])
    def test_clean_process_replay(self):
        with tempfile.TemporaryDirectory() as td:
            for seed in (101,109):
                out=Path(td)/f'{seed}.sld'; env=dict(os.environ,PYTHONHASHSEED=str(seed))
                p=subprocess.run([sys.executable,str(HERE/'seedlean_dag.py'),'pack',str(HERE/'arithmetic.sl'),'-o',str(out)],env=env,capture_output=True)
                self.assertEqual(p.returncode,0,p.stderr); self.assertEqual(out.read_bytes(),self.blob)
    def test_cli_pins_and_unpack(self):
        with tempfile.TemporaryDirectory() as td:
            inp=Path(td)/'x.sld'; out=Path(td)/'x.sl'; inp.write_bytes(self.blob)
            cmd=[sys.executable,str(HERE/'seedlean_dag.py')]
            for h,rc in ((self.baseline['add_comm'],0),('0'*64,1)):
                p=subprocess.run(cmd+['check',str(inp),'--expect','add_comm='+h],capture_output=True); self.assertEqual(p.returncode,rc,p.stderr)
            p=subprocess.run(cmd+['unpack',str(inp),'-o',str(out)],capture_output=True); self.assertEqual(p.returncode,0,p.stderr)
            self.assertEqual(s.load(out).env,self.k.env)
    def test_address_independent_of_table_offsets(self):
        p=d.Pool(); q=d.Pool(); p.intern(('s',2))
        a=p.term(('a',('c','Nat.succ'),('c','Nat.zero'))); b=q.term(('a',('c','Nat.succ'),('c','Nat.zero')))
        self.assertNotEqual(a,b); self.assertEqual(p.hashes[a],q.hashes[b])

if __name__=='__main__': unittest.main(verbosity=2)
