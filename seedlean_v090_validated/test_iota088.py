import unittest,copy
from unittest.mock import patch
from pathlib import Path
import seedlean_iota as s
import seedlean_refine as r
import seedlean_dependent as d
import iota_fixtures as f
import iota_raw_oracle as raw
import iota_audit as a
import parallel_audit_refl_hotfix087 as prior
import verify_windows_evidence_v087 as ev
import verify_iota_benchmark088 as bench
class IotaTests(unittest.TestCase):
    def runq(self,q,**kw):return s.verify(r.canonical(q),**kw)
    def test_vectors(self):
        for seed,label,q,end in f.vectors():
            with self.subTest(seed=seed,label=label):
                report=self.runq(q)
                self.assertEqual(report['developed'],end)
                self.assertEqual(report['finite_triangle'],'ACCEPT')
                self.assertEqual(report['development'],'DUAL_ACCEPT')
                self.assertEqual(report['full_raw_confluence'],'NATIVE_PENDING_CLOSED_VALUES')
    def test_raw_inclusion(self):
        for seed,label,q,end in f.vectors():
            with self.subTest(seed=seed,label=label):
                w=d.Work(1000000);t=q['term'];g=q['globals'];n=q['ambient']
                self.assertLessEqual(raw.steps(t,g,n,w),s.outcomes(t,g,n,w))
    def test_new_iota_not_parallel(self):
        t=f.rec(0,f.N,f.Z,f.I,f.redex(f.Z));w=d.Work(100000)
        self.assertNotIn(f.Z,s.outcomes(t,{},0,w))
        d1=self.runq(f.req(t))['developed'];self.assertEqual(d1,f.rec(0,f.N,f.Z,f.I,f.Z))
        self.assertEqual(self.runq(f.req(d1))['developed'],f.Z)
    def test_new_iota_delta(self):
        t=f.rec(1,f.N,f.Z,f.I,f.G);g={'g.k':f.Z}
        self.assertNotIn(f.Z,s.outcomes(t,g,0,d.Work(100000)))
    def test_new_beta_not_parallel(self):
        t=f.A(f.rec(1,f.N,f.I,f.I,f.Z),f.Z)
        self.assertNotIn(f.Z,s.outcomes(t,{},0,d.Work(100000)))
    def test_open_delta_reject(self):
        with self.assertRaisesRegex(r.Failure,'open global'):self.runq(f.req(f.G,1,{'g.k':f.V(0)}))
    def test_shadow_reject(self):
        with self.assertRaises(r.Failure):self.runq(f.req(f.Z,0,{'Nat.zero':f.N}))
    def test_bad_rec_name(self):
        with self.assertRaises(r.Failure):self.runq(f.req(('c','Nat.rec.01')))
    def test_bad_scope(self):
        with self.assertRaises(r.Failure):self.runq(f.req(f.V(0)))
    def test_work_abstention(self):
        with self.assertRaises(r.Abstain):self.runq(f.req(f.rec(1,f.N,f.Z,f.I,f.Z)),limit=1)
    def test_mode_reject(self):
        with self.assertRaises(r.Failure):self.runq(f.req(f.Z,mode='normalize'))
    def test_compact(self):
        q=next(f.vectors())[2];report=self.runq(q)
        self.assertEqual(self.runq(q,compact=True),{k:v for k,v in report.items() if k!='developed'})
    def test_develop_only(self):
        self.assertEqual(self.runq(f.req(f.Z,mode='develop'))['finite_triangle'],'NOT_CHECKED')
    def test_oracle_disagreement(self):
        with patch.object(s,'oracle_develop',return_value=f.N):
            with self.assertRaisesRegex(r.Failure,'independent development mismatch'):self.runq(f.req(f.Z))
    def test_outcome_bound(self):
        t=f.Z
        for i in range(9):t=f.P(f.rec(0,f.N,f.Z,f.I,f.Z),t)
        with self.assertRaises(r.Abstain):self.runq(f.req(t))
    def test_plan(self):
        m,st=a.plan();_,prev=prior.plan()
        self.assertEqual(st[1:60],prev[1:]);self.assertTrue(st[0]['source'].startswith(prev[0]['source']))
        self.assertEqual(m['counts'],dict(baseline_theorems=289,baseline_examples=1968,new_theorem_candidates=35,new_examples=175))
        self.assertEqual(len(st),71)
    def test_prior_receipt(self):
        self.assertEqual(ev.receipt_evidence(a.jsonload(ev.H/ev.RECEIPT))['total_axiom_audits'],289)
    def test_audit_rejection(self):
        for rc,o in [(0,b'warning: fake'),(0,b'sorryAx'),(1,b''),(0,b'SEEDLEANBAD')]:
            with self.assertRaises(r.Failure):a.parse_log(rc,o,b'',[])
    def test_incomplete_receipt(self):
        m,st=a.plan()
        with self.assertRaises(r.Failure):a.evidence(dict(plan=m,lean_version=ev.LEAN,core_olean_sha256='0'*64,stages=[]),m,st)
    def test_benchmark_consistency(self):
        self.assertEqual(bench.verify(Path(__file__).resolve().parent/'iota_benchmark_v088.json')['consistency'],'ACCEPT')
if __name__=='__main__':unittest.main()
