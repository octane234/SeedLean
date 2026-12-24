import copy,json,unittest
import inversion_fixtures as fx
import seedlean_inversion as inv
import seedlean_refine as r
import inversion_audit as a
import reduction_audit_hotfix084 as old
import seedlean_dependent as d
from dependent_fixtures import N,Z,U,V,PI,LAM,APP,ALIAS

class InversionTests(unittest.TestCase):
    def test_positive(self):
        for label,q in fx.positive():
            with self.subTest(label=label):
                out=inv.verify(r.canonical(q))
                self.assertEqual(out['certificate'],'DUAL_ACCEPT')
                self.assertEqual(out['conversion_needed'],label=='converted_claim')
                self.assertEqual(out['typing_regularity'],'NATIVE_PENDING')
    def test_negative(self):
        for label,q in fx.negative():
            with self.subTest(label=label):
                with self.assertRaises((r.Failure,r.Abstain)):inv.verify(r.canonical(q))
    def test_named(self):self.assertEqual(fx.controls(),dict(positive=109,negative=16,converted_claim=1,independent_named=51))
    def test_compact(self):
        q=r.canonical(fx.request((),Z,ALIAS));full=inv.verify(q);small=inv.verify(q,compact=True)
        self.assertEqual({k:v for k,v in full.items() if k not in ('head_type','claimed_type')},small)
    def test_low_budget(self):
        with self.assertRaises(r.Abstain):inv.verify(r.canonical(fx.request((),Z,N)),limit=1)
    def test_duplicate_json(self):
        with self.assertRaises(r.Failure):inv.verify(b'{"version":"0.8.5","version":"0.8.5"}')
    def test_context_bound(self):
        with self.assertRaises(r.Abstain):inv.verify(r.canonical(fx.request((N,)*65,Z,N)))
    def test_rec_universes(self):
        for u in range(31):
            t=('c','Nat.rec.'+str(u));ty=d.primitive_type(t[1]);out=inv.verify(r.canonical(fx.request((),t,ty)))
            self.assertEqual(out['head_type_sort'],0 if u==0 else u+1)
    def test_scope_counterexample(self):
        with self.assertRaises(r.Failure):inv.verify(r.canonical(fx.request((V(0),),V(0),V(1))))
    def test_plan(self):
        m,s=a.plan();pm,ps=old.plan()
        self.assertEqual(m['counts'],dict(baseline_theorems=175,baseline_examples=1606,new_theorem_candidates=27,new_examples=120))
        self.assertEqual(s[1:36],ps[1:])
        self.assertTrue(s[0]['source'].startswith(ps[0]['source']))
        self.assertEqual(len(s),44)
    def test_audit_fail_closed(self):
        for rc,o,e in [(1,b'',b''),(0,b'warning: fake',b''),(0,b'sorryAx',b''),(0,b'SEEDLEANWRONG',b'')]:
            with self.assertRaises(r.Failure):a.parse_log(rc,o,e,[])
    def test_audit_duplicate(self):
        with self.assertRaises(r.Failure):a.parse_log(0,b'SEEDLEANX\nSEEDLEANX',b'', ['SEEDLEANX'])
    def test_audit_missing(self):
        with self.assertRaises(r.Failure):a.parse_log(0,b'',b'', ['SEEDLEANX'])
    def test_unapproved_axiom(self):
        with self.assertRaises(r.Failure):a.parse_log(0,b"'SeedLeanFormal.Inversion085.fake' depends on axioms: [choiceFake]",b'', ['SeedLeanFormal.Inversion085.fake'])
    def test_no_fake_baseline(self):
        with self.assertRaises(r.Failure):a.parse_log(0,b'',b'',[],{})
    def test_incomplete_receipt(self):
        meta,stages=a.plan()
        with self.assertRaises(r.Failure):a.evidence(dict(plan=meta,lean_version='Lean (version 4.36.0,',core_olean_sha256='0'*64,stages=[]),meta,stages)
if __name__=='__main__':unittest.main()
