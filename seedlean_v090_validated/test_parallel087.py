import unittest,copy
from unittest.mock import patch
import seedlean_parallel as s
import seedlean_refine as r
import seedlean_dependent as d
import parallel_fixtures as f
import parallel_audit as a
import rigidity_audit as old
import verify_windows_evidence_v086 as ev
import verify_rigidity_benchmark086 as b
class ParallelTests(unittest.TestCase):
    def runq(self,q,**kw):return s.verify(r.canonical(q),**kw)
    def test_vectors(self):
        for seed,label,q,end in f.vectors():
            with self.subTest(seed=seed,label=label):
                out=self.runq(q);self.assertEqual(out['developed'],end)
                self.assertEqual(out['finite_triangle'],'ACCEPT');self.assertEqual(out['development'],'DUAL_ACCEPT')
                self.assertEqual(out['full_raw_confluence'],'UNPROVEN')
    def test_compact(self):
        q=next(f.vectors())[2];full=self.runq(q)
        self.assertEqual(self.runq(q,compact=True),{k:v for k,v in full.items() if k!='developed'})
    def test_develop_mode(self):
        q=next(f.vectors())[2];q['mode']='develop';out=self.runq(q)
        self.assertEqual(out['finite_triangle'],'NOT_CHECKED');self.assertIsNone(out['outcomes'])
    def test_open_delta(self):
        with self.assertRaisesRegex(r.Failure,'open global'):self.runq(f.req(f.G,0,{'g.id':f.V(0)}))
    def test_open_at_ambient(self):
        with self.assertRaisesRegex(r.Failure,'open global'):self.runq(f.req(f.G,4,{'g.id':f.V(0)}))
    def test_bad_scope(self):
        with self.assertRaises(r.Failure):self.runq(f.req(f.V(0)))
    def test_bad_mode(self):
        q=f.req(f.N);q['mode']='normalize'
        with self.assertRaises(r.Failure):self.runq(q)
    def test_bool_ambient(self):
        with self.assertRaises(r.Failure):self.runq(f.req(f.N,True))
    def test_primitive_shadow(self):
        with self.assertRaises(r.Failure):self.runq(f.req(f.N,0,{'Nat':f.N}))
    def test_duplicate_key(self):
        with self.assertRaises(r.Failure):s.verify(b'{"version":"0.8.7","version":"0.8.7"}')
    def test_unknown_extra(self):
        q=f.req(f.N);q['approved']=True
        with self.assertRaises(r.Failure):self.runq(q)
    def test_work(self):
        with self.assertRaises(r.Abstain):self.runq(f.req(f.N),limit=1)
    def test_global_bound(self):
        with self.assertRaises(r.Abstain):self.runq(f.req(f.N,0,{f'g.k{i}':f.N for i in range(33)}))
    def test_independent_mismatch(self):
        q=f.req(f.redex(f.Z))
        with patch.object(s,'develop',return_value=f.N):
            with self.assertRaisesRegex(r.Failure,'independent development mismatch'):self.runq(q)
    def test_outcome_bound(self):
        t=f.V(0)
        for i in range(9):t=f.P(f.redex(f.S(i)),t)
        with self.assertRaises(r.Abstain):self.runq(f.req(t,1))
    def test_opaque(self):
        self.assertEqual(self.runq(f.req(f.G))['developed'],f.G)
    def test_new_redex_not_contracted(self):
        q=f.req(f.A(f.G,f.Z),0,{'g.id':f.I});self.assertEqual(self.runq(q)['developed'],f.A(f.I,f.Z))
    def test_recursive_delta_no_loop(self):
        self.assertEqual(self.runq(f.req(f.G,0,{'g.id':f.G}))['developed'],f.G)
    def test_iota_inert(self):
        q=next(q for _,l,q,_ in f.vectors() if l=='iota_inert')
        self.assertEqual(self.runq(q)['developed'],q['term'])
    def test_plan(self):
        m,st=a.plan();_,past=old.plan()
        self.assertEqual(m['counts'],dict(baseline_theorems=239,baseline_examples=1832,new_theorem_candidates=50,new_examples=136))
        self.assertEqual(st[1:51],past[1:]);self.assertTrue(st[0]['source'].startswith(past[0]['source']))
        self.assertEqual(len(st),60)
    def test_audit_fail_closed(self):
        for rc,o,e in [(1,b'',b''),(0,b'warning: fake',b''),(0,b'sorryAx',b''),(0,b'SEEDLEANWRONG',b'')]:
            with self.assertRaises(r.Failure):a.parse_log(rc,o,e,[])
    def test_incomplete_receipt(self):
        m,st=a.plan()
        with self.assertRaises(r.Failure):a.evidence(dict(plan=m,lean_version=ev.LEAN,core_olean_sha256='0'*64,stages=[]),m,st)
    def test_prior_receipt(self):
        self.assertEqual(ev.receipt_evidence(old.jsonload(ev.H/ev.RECEIPT))['total_axiom_audits'],239)
    def test_prior_receipt_tamper(self):
        rec=old.jsonload(ev.H/ev.RECEIPT);rec['stages'].pop()
        with self.assertRaises(r.Failure):ev.receipt_evidence(rec)
    def test_prior_benchmark(self):
        self.assertEqual(b.verify(ev.H/'windows_rigidity_benchmark_v086.json')['consistency'],'ACCEPT')
if __name__=='__main__':unittest.main()
