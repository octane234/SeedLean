import unittest,copy
import seedlean_rigidity as s
import seedlean_refine as r
import rigidity_fixtures as fx
import rigidity_audit as a
import inversion_audit_fixture_hotfix085 as prior
from unittest.mock import patch

class RigidityTests(unittest.TestCase):
    def runq(self,q,**kw):return s.verify(r.canonical(q),**kw)
    def test_vectors(self):
        for seed,label,q,out in fx.vectors():
            with self.subTest(seed=seed,label=label):
                res=self.runq(q);self.assertEqual(res['common'],out)
                self.assertEqual(res['syntax_certificate'],'DUAL_ACCEPT')
                self.assertEqual(res['pi_projection'],'DUAL_ACCEPT' if q['left'][0]==q['right'][0]=='p' else 'NOT_APPLICABLE')
                self.assertEqual(res['pi_injectivity'],'UNPROVEN')
    def test_compact(self):
        q=next(fx.vectors())[2];full=self.runq(q)
        self.assertEqual(self.runq(q,compact=True),{k:v for k,v in full.items() if k not in ('common','components')})
    def test_partial_projection(self):
        q=next(fx.vectors())[2];out=self.runq(q)
        self.assertEqual(out['components'][0]['left_paths'],[[]])
        self.assertEqual(out['components'][1]['right_paths'],[[]])
    def test_distinct_sorts(self):
        with self.assertRaises(r.Failure):self.runq(fx.req(0,fx.S(0),fx.S(1),[],[]))
    def test_pi_sort(self):
        with self.assertRaises(r.Failure):self.runq(fx.req(0,fx.P(fx.N,fx.N),fx.S(1),[],[]))
    def test_missing_step(self):
        q=next(fx.vectors())[2];q['left_paths']=[]
        with self.assertRaises(r.Failure):self.runq(q)
    def test_invalid_path(self):
        q=next(fx.vectors())[2];q['left_paths']=[[2]]
        with self.assertRaises(r.Failure):self.runq(q)
    def test_boolean_path(self):
        q=next(fx.vectors())[2];q['left_paths']=[[True]]
        with self.assertRaises(r.Failure):self.runq(q)
    def test_root_pi(self):
        q=next(fx.vectors())[2];q['left_paths']=[[]]
        with self.assertRaises(r.Failure):self.runq(q)
    def test_scope(self):
        with self.assertRaises(r.Failure):self.runq(fx.req(0,fx.V(0),fx.V(0),[],[]))
    def test_unchecked_delta_not_supported(self):
        t=('c','bad')
        with self.assertRaises(r.Failure):self.runq(fx.req(0,t,t,[],[]))
    def test_bad_ambient(self):
        q=next(fx.vectors())[2];q['ambient']=True
        with self.assertRaises(r.Failure):self.runq(q)
    def test_work_limit(self):
        with self.assertRaises(r.Abstain):self.runq(next(fx.vectors())[2],limit=1)
    def test_steps_limit(self):
        q=next(fx.vectors())[2];q['left_paths']=[[]]*65
        with self.assertRaises(r.Abstain):self.runq(q)
    def test_duplicate_key(self):
        with self.assertRaises(r.Failure):s.verify(b'{"version":"0.8.6","version":"0.8.6"}')
    def test_fake_extra_key(self):
        q=next(fx.vectors())[2];q['native']='ACCEPT'
        with self.assertRaises(r.Failure):self.runq(q)
    def test_independent_replay_detects_corruption(self):
        q=next(fx.vectors())[2]
        with patch.object(s.red,'beta',side_effect=lambda t,p,n,w:t):
            with self.assertRaises(r.Failure):self.runq(q)
    def test_nonconvertibility_not_claimed(self):
        q=next(fx.vectors())[2];q['left_paths']=[]
        with self.assertRaisesRegex(r.Failure,'no conclusion about convertibility'):self.runq(q)
    def test_plan(self):
        m,st=a.plan();_,old=prior.plan()
        self.assertEqual(m['counts'],dict(baseline_theorems=202,baseline_examples=1726,new_theorem_candidates=37,new_examples=106))
        self.assertEqual(st[1:44],old[1:]);self.assertTrue(st[0]['source'].startswith(old[0]['source']))
        self.assertEqual(len(st),51)
    def test_fail_closed(self):
        for rc,o,e in [(1,b'',b''),(0,b'warning: fake',b''),(0,b'sorryAx',b''),(0,b'SEEDLEANWRONG',b'')]:
            with self.assertRaises(r.Failure):a.parse_log(rc,o,e,[])
    def test_incomplete_receipt(self):
        meta,st=a.plan()
        with self.assertRaises(r.Failure):a.evidence(dict(plan=meta,lean_version='Lean (version 4.36.0,',core_olean_sha256='0'*64,stages=[]),meta,st)
    def test_unapproved_axiom(self):
        with self.assertRaises(r.Failure):a.parse_log(0,b"'SeedLeanFormal.Rigidity086.fake' depends on axioms: [fake]",b'', ['SeedLeanFormal.Rigidity086.fake'])
if __name__=='__main__':unittest.main()
