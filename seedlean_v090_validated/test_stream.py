"""Streaming regression, differential, adversarial and resource-contract tests."""
import hashlib
import io
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
import seedlean as s
import seedlean_dag as d
import seedlean_stream as m
HERE=Path(__file__).resolve().parent


def raw_stream(blobs):
    payload=m.HEADER+m.u32(len(blobs))+b''.join(m.u32(len(b))+b for b in blobs)
    return payload+hashlib.sha256(payload).digest()
def decls(text): return dict(s.declaration(x) for x in s.forms(text.splitlines()))
def blob(env): return raw_stream([d.encode({n:x}) for n,x in env.items()])
def baseline(env): return d.admit(env.items())
def digests(k): return {n:s.statement_digest(k,n) for n,x in k.env.items() if x.kind=='theorem'}

def independent_liveness(env):
    names=list(env); graph={n:(s.dependencies(x.typ)|s.dependencies(x.value))&env.keys() for n,x in env.items()}
    last=dict(zip(names,range(len(names))))
    for i,n in enumerate(names):
        frontier=[n]; seen=set()
        while frontier:
            x=frontier.pop()
            if x in seen: continue
            seen.add(x); last[x]=max(last[x],i); frontier.extend(graph[x])
    return [last[n] for n in names],max(sum(j<=i<=last[n] for j,n in enumerate(names)) for i in range(len(names)))

class StreamTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.arith=s.load(HERE/'arithmetic.sl'); cls.expected=digests(cls.arith)
        cls.data=blob(cls.arith.env)
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup); self.p=Path(self.tmp.name)/'test.sls'
    def write(self,data): self.p.write_bytes(data); return self.p
    def verify(self,data=None,**kwargs): return m.verify(self.write(self.data if data is None else data),**kwargs)
    def plan(self,data):
        with tempfile.TemporaryFile() as f: return m.plan_stream(io.BytesIO(data),f,m.Contract())
    def test_all_fingerprints(self):
        r=self.verify(); self.assertEqual(r['fingerprints'],self.expected); self.assertEqual(r['work_units'],21596)
        frozen={line.split()[0]:line.split()[1] for line in (HERE/'baseline_v02_arithmetic_results.txt').read_text().splitlines() if len(line.split())==2}
        self.assertEqual(frozen,self.expected)
    def test_zero_cache(self):
        r=self.verify(c=replace(m.Contract(),env_entries=0,env_nodes=0)); self.assertEqual(r['fingerprints'],self.expected); self.assertEqual(r['env_cache_peak_entries'],0); self.assertGreater(r['reloads'],0)
    def test_tiny_cache(self):
        r=self.verify(c=replace(m.Contract(),env_entries=1,env_nodes=20)); self.assertEqual(r['fingerprints'],self.expected); self.assertLessEqual(r['env_cache_peak_entries'],1); self.assertLessEqual(r['env_cache_peak_expanded'],20)
    def test_lru(self): self.assertEqual(self.verify(policy='lru')['fingerprints'],self.expected)
    def test_infer_cache(self):
        r=self.verify(c=replace(m.Contract(),infer_entries=64,infer_nodes=5000)); self.assertEqual(r['fingerprints'],self.expected); self.assertEqual(r['work_units'],21596); self.assertGreater(r['infer_cache_hits'],0); self.assertLessEqual(r['infer_cache_peak_expanded'],5000)
    def test_small_infer_cache(self):
        r=self.verify(c=replace(m.Contract(),infer_entries=1,infer_nodes=10)); self.assertEqual(r['fingerprints'],self.expected); self.assertLessEqual(r['infer_cache_peak_entries'],1); self.assertLessEqual(r['infer_cache_peak_expanded'],10)
    def test_plan_independent(self):
        p=self.plan(self.data); last,peak=independent_liveness(self.arith.env); self.assertEqual(p.last,last); self.assertEqual(p.max_live,peak)
    def test_transitive_hidden_use(self):
        env=decls('(def a Nat Nat.zero)\n(def b Nat a)\n(def c Nat b)\n(def d Nat c)'); p=self.plan(blob(env)); self.assertEqual(p.last,[3,3,3,3]); self.assertEqual(p.max_live,4)
    def test_independent_decls(self):
        env=decls('\n'.join(f'(def n{i} Nat Nat.zero)' for i in range(20))); r=self.verify(blob(env)); self.assertEqual(r['conservative_live_peak'],1); self.assertEqual(r['dead_evictions'],20); self.assertEqual(r['reloads'],0)
    def test_seeded_graphs(self):
        for seed in range(101,110):
            rng=random.Random(seed); env=decls('(def n0 Nat Nat.zero)')
            for i in range(1,25):
                a,b=rng.randrange(i),rng.randrange(i)
                env.update(decls(f'(def n{i} Nat ((lam x Nat n{a}) n{b}))'))
            data=blob(env); p=self.plan(data); last,peak=independent_liveness(env); self.assertEqual(p.last,last); self.assertEqual(p.max_live,peak)
            k=baseline(env)
            for policy in ('live','lru'):
                r=self.verify(data,c=replace(m.Contract(),env_entries=2,infer_entries=8),policy=policy); self.assertEqual(r['work_units'],k.total_steps)
    def test_all_extracted(self):
        for name,h in self.expected.items():
            env={n:self.arith.env[n] for n in s.closure(self.arith,[name])}
            r=self.verify(blob(env),expected={name:h}); self.assertEqual(r['fingerprints'][name],h)
    def test_pin_wrong(self):
        with self.assertRaises(s.Reject): self.verify(expected={'add_comm':'0'*64})
    def test_pin_missing(self):
        with self.assertRaises(s.Reject): self.verify(expected={'not_there':'0'*64})
    def test_no_fingerprints(self):
        r=self.verify(fingerprints=False); self.assertEqual(r['fingerprints'],{}); self.assertEqual(r['theorems'],31)
    def test_corruption(self):
        rng=random.Random(101)
        for i in rng.sample(range(len(self.data)),30):
            data=bytearray(self.data); data[i]^=1
            with self.assertRaises(s.Reject): self.verify(bytes(data))
    def test_truncation(self):
        for n in (0,1,36,40,len(self.data)-1):
            with self.assertRaises(s.Reject): self.verify(self.data[:n])
    def test_trailing(self):
        with self.assertRaises(s.Reject): self.verify(self.data+b'x')
    def test_empty(self):
        with self.assertRaises(s.Reject): self.verify(raw_stream([]))
    def test_forward(self):
        with self.assertRaises(s.Reject): self.verify(blob(decls('(def a Nat b)\n(def b Nat Nat.zero)')))
    def test_self_ref(self):
        with self.assertRaises(s.Reject): self.verify(blob(decls('(def a Nat a)')))
    def test_duplicate(self):
        b=d.encode(decls('(def a Nat Nat.zero)'))
        with self.assertRaises(s.Reject): self.verify(raw_stream([b,b]))
    def test_multi_decl_frame(self):
        with self.assertRaises(s.Reject): self.verify(raw_stream([d.encode(decls('(def a Nat Nat.zero)\n(def b Nat a)'))]))
    def test_valid_checksum_invalid_math(self):
        with self.assertRaises(s.Reject): self.verify(blob(decls('(def a Nat (Sort 0))')))
    def test_late_invalid_math(self):
        with self.assertRaises(s.Reject): self.verify(blob(decls('(def a Nat Nat.zero)\n(def b Nat (Sort 0))')))
    def test_context_misuse(self):
        # Same v0 node has different types under Nat and Prop. A term-only cache is unsound.
        bad=decls('(def a (Pi x Nat Nat) (lam x Nat x))\n(def b (Pi x Prop Nat) (lam x Prop x))')
        for cap in (0,1,64):
            with self.assertRaises(s.Reject): self.verify(blob(bad),c=replace(m.Contract(),infer_entries=cap))
    def test_context_same_declaration(self):
        bad=decls('(def bad Nat ((lam f (Pi x Nat Nat) ((lam g (Pi x Prop Nat) Nat.zero) (lam x Prop x))) (lam x Nat x)))')
        for cap in (0,64):
            with self.assertRaises(s.Reject): self.verify(blob(bad),c=replace(m.Contract(),infer_entries=cap))
    def test_unadmitted_unavailable(self):
        with tempfile.TemporaryFile() as f:
            p=m.plan_stream(io.BytesIO(self.data),f,m.Contract()); env=m.CheckedEnv(f,p,m.Contract(),'live')
            self.assertNotIn(p.frames[0].name,env)
            with self.assertRaises(KeyError): _=env[p.frames[0].name]
            with self.assertRaises(s.Reject): env[p.frames[0].name]=env.read_frame(0)
    def test_snapshot_tamper(self):
        with tempfile.TemporaryFile() as f:
            p=m.plan_stream(io.BytesIO(self.data),f,m.Contract()); env=m.CheckedEnv(f,p,m.Contract(),'live'); f.seek(p.frames[0].offset); f.write(b'X')
            with self.assertRaises(s.Reject): env.read_frame(0)
    def test_snapshot_isolation(self):
        with tempfile.TemporaryFile() as f:
            self.write(self.data)
            with self.p.open('rb') as source: p=m.plan_stream(source,f,m.Contract())
            self.p.write_bytes(b'changed'); env=m.CheckedEnv(f,p,m.Contract(),'live'); self.assertEqual(env.read_frame(0),next(iter(self.arith.env.values())))
    def test_byte_limit(self):
        with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),max_bytes=len(self.data)-1))
    def test_frame_limit(self):
        with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),max_frame=20))
    def test_decl_limit(self):
        with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),max_decls=44))
    def test_edge_limit(self):
        with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),max_edges=0))
    def test_expanded_limit(self):
        with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),max_expanded=1))
    def test_work_limit(self):
        with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),steps=1))
    def test_total_budget(self):
        for cap in (0,64):
            with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),total_steps=21595,infer_entries=cap))
            self.assertEqual(self.verify(c=replace(m.Contract(),total_steps=21596,infer_entries=cap))['work_units'],21596)
    def test_reload_budget(self):
        with self.assertRaises(m.Exhausted): self.verify(c=replace(m.Contract(),env_entries=0,max_reloads=0))
    def test_deterministic_writer(self):
        m.write_stream(self.arith.env,self.p); a=self.p.read_bytes(); m.write_stream(self.arith.env,self.p); self.assertEqual(a,self.p.read_bytes()); self.assertEqual(a,self.data)
    def test_writer_atomic_failure(self):
        self.p.write_bytes(b'original'); bad=decls('(def a Nat (Sort 0))')
        with self.assertRaises(s.Reject): m.write_stream(bad,self.p)
        self.assertEqual(self.p.read_bytes(),b'original')
    def test_cli_abstain(self):
        self.write(self.data); p=subprocess.run([sys.executable,str(HERE/'seedlean_stream.py'),'check',str(self.p),'--steps','1'],capture_output=True,text=True)
        self.assertEqual(p.returncode,2); self.assertIn('ABSTAIN',p.stderr); self.assertNotIn('ACCEPT',p.stdout)
    def test_cli_reject(self):
        self.write(blob(decls('(def a Nat (Sort 0))'))); p=subprocess.run([sys.executable,str(HERE/'seedlean_stream.py'),'check',str(self.p)],capture_output=True,text=True)
        self.assertEqual(p.returncode,1); self.assertNotIn('ACCEPT',p.stdout)
    def test_cache_bounds(self):
        c=m.BoundedCache(2,5); c.put(1,'a',2); c.put(2,'b',3); self.assertEqual(c.get(1),'a'); c.put(3,'c',3); self.assertNotIn(2,c.data); self.assertEqual(c.weight,5); c.put(4,'d',6); self.assertNotIn(4,c.data)
    def test_no_partial_result(self):
        self.write(blob(decls('(def a Nat Nat.zero)\n(def b Nat (Sort 0))')))
        with self.assertRaises(s.Reject): m.verify(self.p)

if __name__=='__main__': unittest.main()
