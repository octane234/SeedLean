"""Differential, adversarial and resource tests for the 0.4.1 metadata layer."""
from dataclasses import replace
from pathlib import Path
import hashlib, random, tempfile, unittest, subprocess, sys
from unittest.mock import patch
import seedlean as s
import seedlean_dag as d
import seedlean_stream as m
import seedlean_meta as a
import reference_dag as ref
from test_stream import independent_liveness, decls, digests
from benchmark_stream import source_for
HERE=Path(__file__).resolve().parent

class MetaTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.k=s.load(HERE/'arithmetic.sl'); cls.blob=(HERE/'arithmetic.sld').read_bytes()
        cls.pins=dict(x.split() for x in (HERE/'baseline_v02_arithmetic_results.txt').read_text().splitlines()[1:])
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup); self.path=Path(self.tmp.name)/'test.sld'
        self.path.write_bytes(self.blob)
    def check(self,blob=None,mode='disk',**kwargs):
        if blob is not None: self.path.write_bytes(blob)
        return a.verify(self.path,mode=mode,**kwargs)
    def bad(self,blob):
        for mode in ('full','disk','auto'):
            with self.subTest(mode=mode),self.assertRaises(s.Reject): self.check(blob,mode=mode)
    def test_all_pins_both_modes(self):
        for mode in ('full','disk','auto'):
            r=self.check(mode=mode,pins=self.pins); self.assertEqual(r['fingerprints'],self.pins); self.assertEqual(r['work_units'],21596)
    def test_reference_decoder(self):
        entries=ref.read_fixture(self.blob)
        with a.workspace(self.path,a.Contract()) as p:
            self.assertEqual([(n,x) for i in range(p.count) for n,x,_ in [p.decode_decl(i)]],entries)
            self.assertEqual(p.n,557)
    def test_csr_independent(self):
        with a.workspace(self.path,a.Contract()) as p:
            names=list(self.k.env)
            for i,x in enumerate(self.k.env.values()):
                self.assertEqual(list(p.deps(i)),sorted(names.index(n) for n in (s.dependencies(x.typ)|s.dependencies(x.value)) if n in self.k.env))
            last,peak=independent_liveness(self.k.env); self.assertEqual(list(p.last),last); self.assertEqual(p.max_live,peak)
            self.assertEqual(p.edge_count,90); self.assertEqual(p.metrics()['edge_disk_bytes'],360)
    def test_packed_accounting(self):
        with a.workspace(self.path,a.Contract()) as p:
            actual=sum(len(x)*getattr(x,'itemsize',1) for x in (p.noff,p.nlen,p.size,p.depth,p.hashes,p.off,p.length,p.t,p.v,p.weight,p.last,p.estart,p.kind,p.dhash))
            self.assertEqual(actual,p.metrics()['packed_retained_bytes']); self.assertLessEqual(actual,p.packed_bytes)
    def test_all_extractions(self):
        for n,h in self.pins.items():
            with self.subTest(n=n):
                b,_=d.pack(self.k,[n]); r=self.check(b,pins={n:h}); self.assertEqual(r['fingerprints'][n],h)
    def test_zero_cache(self):
        r=self.check(c=replace(a.Contract(),env_entries=0)); self.assertEqual(r['fingerprints'],self.pins); self.assertEqual(r['env_cache_peak_entries'],0); self.assertGreater(r['reloads'],0)
    def test_bounded_cache(self):
        r=self.check(c=replace(a.Contract(),env_entries=2,env_nodes=20,infer_entries=4,infer_nodes=100)); self.assertEqual(r['fingerprints'],self.pins); self.assertEqual(r['work_units'],21596); self.assertLessEqual(r['env_cache_peak_entries'],2); self.assertLessEqual(r['env_cache_peak_expanded'],20)
    def test_inference_cache(self):
        r=self.check(c=replace(a.Contract(),infer_entries=64,infer_nodes=5000)); self.assertEqual(r['fingerprints'],self.pins); self.assertEqual(r['work_units'],21596); self.assertGreater(r['infer_cache_hits'],0)
    def test_auto_routes(self):
        self.assertEqual(self.check(mode='auto')['mode'],'full'); self.assertEqual(self.check(mode='auto',c=replace(a.Contract(),full_hint_bytes=0))['mode'],'disk'); self.assertEqual(self.check(mode='auto',c=replace(a.Contract(),env_entries=0))['mode'],'disk')
    def test_auto_large_repeat(self):
        env=decls(source_for("repeat",2048)); self.path.write_bytes(d.encode(env)); r=self.check(mode="auto",fingerprints=False); self.assertEqual(r["mode"],"disk"); self.assertEqual(r["work_units"],65536)
    def test_full_rejects_disk_only_contract(self):
        with self.assertRaises(s.Reject): self.check(mode="full",c=replace(a.Contract(),env_entries=0))
    def test_seeded_graphs(self):
        for seed in range(101,110):
            rng=random.Random(seed); env=decls('(def n0 Nat Nat.zero)')
            for i in range(1,25):
                x,y=rng.randrange(i),rng.randrange(i); env.update(decls(f'(def n{i} Nat ((lam x Nat n{x}) n{y}))'))
            self.path.write_bytes(d.encode(env)); k=d.admit(env.items()); last,peak=independent_liveness(env)
            with a.workspace(self.path,a.Contract()) as p: self.assertEqual(list(p.last),last); self.assertEqual(p.max_live,peak)
            for policy in ('live','lru'):
                r=self.check(c=replace(a.Contract(),env_entries=2),policy=policy); self.assertEqual(r['work_units'],k.total_steps)
    def test_windows_graph_replay(self):
        import json
        data=json.loads((HERE/'windows_v04_graph.json').read_text())
        for kind,rows in data.items():
            env=decls(source_for(kind,512)); self.path.write_bytes(d.encode(env))
            for row in rows:
                r=self.check(c=replace(a.Contract(),env_entries=row['capacity']),policy=row['policy'],fingerprints=False)
                for key in ('work_units','conservative_live_peak','env_cache_peak_entries','env_cache_peak_expanded','reloads','dead_evictions'): self.assertEqual(r[key],row[key],(kind,row['capacity'],row['policy'],key))
    def test_snapshot_node_mutation(self):
        with a.workspace(self.path,a.Contract()) as p:
            i=p.t[0]; p.snapshot.seek(p.noff[i]); p.snapshot.write(b'\xff'); p.snapshot.flush()
            with self.assertRaises(s.Reject): a.check_plan(p,p.c)
    def test_snapshot_decl_mutation(self):
        with a.workspace(self.path,a.Contract()) as p:
            p.snapshot.seek(p.off[0]); p.snapshot.write(b'\xff'); p.snapshot.flush()
            with self.assertRaises(s.Reject): a.check_plan(p,p.c)
    def test_source_mutation_isolated(self):
        with a.workspace(self.path,a.Contract()) as p:
            self.path.write_bytes(b'bad'); self.assertEqual(a.check_plan(p,p.c)['fingerprints'],self.pins)
    def test_unadmitted_unavailable(self):
        with a.workspace(self.path,a.Contract()) as p:
            env=a.Env(p,p.c,'live'); self.assertNotIn(p.name(0),env)
            with self.assertRaises(KeyError): env[p.name(0)]
            with self.assertRaises(s.Reject): env[p.name(0)]=p.decode_decl(0)[1]
    def test_hash_collision(self):
        with patch.object(a,'addr',return_value=b'\0'*32):
            with self.assertRaisesRegex(s.Reject,'collision'): self.check()
    def test_corruption(self):
        rng=random.Random(101)
        for i in rng.sample(range(len(self.blob)),20):
            b=bytearray(self.blob); b[i]^=1; self.bad(bytes(b))
    def test_truncation(self):
        for i in (0,4,36,100,len(self.blob)-1): self.bad(self.blob[:i])
    def test_trailing(self): self.bad(self.blob+b'x')
    def test_noncanonical_order(self): self.bad(d.assemble([('c','Nat.zero'),('c','Nat')],[(0,'z',1,0)]))
    def test_unreachable(self): self.bad(d.assemble([('c','Nat'),('c','Nat.zero'),('s',1)],[(0,'z',0,1)]))
    def test_duplicate_node(self): self.bad(d.assemble([('c','Nat'),('c','Nat'),('c','Nat.zero')],[(0,'z',0,2)]))
    def test_cycle(self): self.bad(d.assemble([('a',0,0)],[(0,'z',0,0)]))
    def test_duplicate_decl(self): self.bad(d.assemble([('c','Nat'),('c','Nat.zero')],[(0,'z',0,1),(0,'z',0,1)]))
    def test_invalid_math(self): self.bad(d.encode(decls('(def z Nat Prop)')))
    def test_context_misuse(self): self.bad(d.encode(decls('(def a (Pi x Nat Nat) (lam x Nat x))\n(def b (Pi x Prop Nat) (lam x Prop x))')))
    def test_forward_self(self):
        for text in ('(def a Nat a)','(def a Nat b)\n(def b Nat Nat.zero)'): self.bad(d.encode(decls(text)))
    def test_wrong_pin(self):
        for mode in ('full','disk'):
            with self.assertRaises(s.Reject): self.check(mode=mode,pins={'add_comm':'0'*64})
    def test_missing_pin(self):
        with self.assertRaises(s.Reject): self.check(pins={'missing':'0'*64})
    def test_budget_common(self):
        for key in ('max_bytes','max_nodes','max_decls','max_edges','max_expanded','steps','total_steps'):
            for mode in ('disk','full'):
                with self.subTest(key=key,mode=mode),self.assertRaises(a.Exhausted): self.check(mode=mode,c=replace(a.Contract(),**{key:1}))
    def test_budget_metadata(self):
        for key in ('max_plan_bytes','max_index_bytes','max_node_reads','max_local_nodes'):
            with self.subTest(key=key),self.assertRaises(a.Exhausted): self.check(c=replace(a.Contract(),**{key:1}))
    def test_reload_budget(self):
        with self.assertRaises(a.Exhausted): self.check(c=replace(a.Contract(),env_entries=0,max_reloads=0))
    def test_cli_abstention(self):
        q=subprocess.run([sys.executable,str(HERE/'seedlean_meta.py'),'check',str(self.path),'--mode','disk','--steps','1'],capture_output=True,text=True); self.assertEqual(q.returncode,2); self.assertNotIn('ACCEPT',q.stdout); self.assertIn('ABSTAIN',q.stderr)
    def test_expansion_attack(self):
        rec=[('c','Nat')]; rec.extend(('a',i-1,i-1) for i in range(1,20)); self.bad(d.assemble(rec,[(0,'z',0,19)]))
    def test_no_fingerprint(self): self.assertEqual(self.check(fingerprints=False)['fingerprints'],{})
    def test_wire_preserved(self): self.assertEqual(d.encode(self.k.env),self.blob)

if __name__=='__main__': unittest.main()
