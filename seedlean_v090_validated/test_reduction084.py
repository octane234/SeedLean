import unittest,copy
from pathlib import Path
import seedlean_reduction as red
import reduction_fixtures as fx
import reduction_formal_fixtures as ff
import reduction_audit as audit
import seedlean_refine as r
import seedlean_dependent as d
from dependent_fixtures import N,Z,S,V,APP,LAM
class ReductionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.positives=list(fx.positive())+list(fx.seeded());cls.negatives=list(fx.negative());cls.meta,cls.stages=audit.plan()
    def test_all_positive(self):
        for label,q,t in self.positives:
            with self.subTest(label=label):self.assertEqual(red.verify(r.canonical(q))['term'],t)
    def test_all_negative(self):
        for label,q in self.negatives:
            with self.subTest(label=label),self.assertRaises((r.Failure,r.Abstain)):red.verify(r.canonical(q))
    def test_named_syntax(self):
        for seed,j,n,t,p in fx.syntax_vectors():
            w=d.Work();red.replay_pair(t,red.beta(t,p,n,w),p,n,w)
    def test_all_six_positions(self):
        for name in ('app_argument','app_function','lambda_body_capture','lambda_domain','pi_domain','pi_body'):
            self.assertTrue(any(x[0]==name for x in self.positives))
    def test_conversion_in_lambda_domain(self):
        q=next(q for l,q,t in self.positives if l=='lambda_domain')
        self.assertEqual(red.verify(r.canonical(q))['conversion_needed_steps'],1)
    def test_dependent_argument_conversion(self):
        q=next(q for l,q,t in self.positives if l=='dependent_argument')
        self.assertEqual(red.verify(r.canonical(q))['conversion_needed_steps'],1)
    def test_compact(self):
        q=self.positives[0][1];a=red.verify(r.canonical(q));b=red.verify(r.canonical(q),compact=True)
        self.assertTrue(all(a[k]==v for k,v in b.items()));self.assertNotIn('term',b)
    def test_budget(self):
        with self.assertRaises(r.Abstain):red.verify(r.canonical(self.positives[0][1]),limit=1)
    def test_offpath_change(self):
        src=APP(S,APP(LAM(N,V(0)),Z))
        with self.assertRaises(r.Failure):red.replay_pair(src,APP(LAM(N,V(0)),Z),(1,),0,d.Work())
    def test_wrong_but_typed_contractum(self):
        src=APP(LAM(N,V(0)),Z)
        with self.assertRaises(r.Failure):red.replay_pair(src,APP(S,Z),(),0,d.Work())
    def test_capture_attack(self):
        src=APP(LAM(N,LAM(N,V(1))),V(0))
        with self.assertRaises(r.Failure):red.replay_pair(src,LAM(N,V(0)),(),1,d.Work())
    def test_duplicate_json(self):
        with self.assertRaises(r.Failure):red.verify(b'{"version":"0.8.4","version":"0.8.4"}')
    def test_bad_json(self):
        with self.assertRaises(r.Failure):red.verify(b'broken')
    def test_excess_steps(self):
        q=dict(self.positives[0][1],paths=[[]]*65)
        with self.assertRaises(r.Abstain):red.verify(r.canonical(q))
    def test_extra_field(self):
        q=dict(self.positives[0][1],claimed_output=Z)
        with self.assertRaises(r.Failure):red.verify(r.canonical(q))
    def test_no_native_claim(self):
        out=red.verify(r.canonical(self.positives[0][1]))
        self.assertEqual(out['formal_reduction_specification'],'NATIVE_PENDING')
        self.assertEqual(out['general_raw_subject_reduction'],'UNPROVEN')
    def test_predecessor_batches_exact(self):
        prev,st=audit.prior_hotfix.plan()
        self.assertEqual(self.stages[1:25],st[1:])
        self.assertTrue(self.stages[0]['source'].startswith(st[0]['source']))
    def test_fixture_partition_exact(self):
        src=b''.join(ff.groups())
        # Ignore only batch progress markers and namespace/import wrappers.
        # Each group starts at a comment and ends just before the next marker/footer.
        import re
        actual=[]
        for s in self.stages[25:]:
            text=s['source'];actual.extend(re.findall(rb'(?m)^-- .*?\n(?:example : .*\n(?:  .*\n)*)',text))
        self.assertEqual(b''.join(actual),src)
        self.assertEqual(sum(s['examples'] for s in self.stages),1606)
    def test_all_audit_names(self):
        self.assertEqual(len([x for x in self.stages[0]['expected'] if x.startswith('SeedLeanFormal.')]),175)
    def test_markers_not_accepted(self):
        with self.assertRaises(r.Failure):audit.parse_log(0,b'SEEDLEAN084_REDUCTION_SPEC_COMPLETE',b'',self.stages[0]['expected'])
    def test_sorryax_rejected(self):
        with self.assertRaises(r.Failure):audit.parse_log(0,b"'SeedLeanFormal.foo' depends on axioms: [sorryAx]",b'', ['SeedLeanFormal.foo'])
    def test_warning_rejected(self):
        with self.assertRaises(r.Failure):audit.parse_log(0,b'file:1:2: warning: injected',b'',[])
    def test_incomplete_receipt(self):
        with self.assertRaises(r.Failure):
            audit.evidence(dict(plan=self.meta,lean_version='Lean (version 4.36.0, synthetic)',core_olean_sha256='0'*64,stages=[]),self.meta,self.stages)
    def test_new_local_timeout(self):
        self.assertEqual(audit.MAX_NATIVE_TIMEOUT,7200)
