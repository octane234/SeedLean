import unittest, json
from pathlib import Path
from unittest.mock import patch
import seedlean_naturality as n
import seedlean_context as c
import seedlean_dependent as d
import seedlean_refine as r
import naturality_fixtures as fx
import naturality_audit as au
from dependent_fixtures import V,N,Z,S,APP,LAM
H=Path(__file__).resolve().parent

class NaturalityTests(unittest.TestCase):
    def test_named_controls(self):
        out=fx.controls()
        self.assertEqual(out['positive_counts'],{'beta':290,'compose':290,'rename':181,'typed_compose':5})
        self.assertEqual(len(out['negative_cases']),12)
    def test_capture(self):
        q=fx.compose(1,1,1,(V(0),),(V(0),),LAM(N,V(1)))
        out=fx.check_one(q); self.assertEqual(out['term'],LAM(N,V(1))); self.assertNotEqual(out['term'],LAM(N,V(0)))
    def test_swap(self):
        out=fx.check_one(fx.compose(2,2,2,(V(1),V(0)),(V(1),V(0)),APP(V(0),V(1))))
        self.assertEqual(out['term'],APP(V(0),V(1)))
    def test_noncommutative_order(self):
        a=fx.check_one(fx.compose(2,2,2,(V(1),V(0)),(V(0),V(0)),V(0)))
        b=fx.check_one(fx.compose(2,2,2,(V(0),V(0)),(V(1),V(0)),V(0)))
        self.assertNotEqual(a['term'],b['term'])
    def test_compact_identity(self):
        q=r.canonical(next(fx.positive())[1]); a=n.verify(q); b=n.verify(q,compact=True)
        self.assertEqual({k:v for k,v in a.items() if k not in ('term','type','images')},b)
    def test_typed_boundary(self):
        self.assertEqual(fx.check_one(dict(next(q for _,q in fx.positive() if q['mode']=='typed_compose')))['typed_certificate'],'DUAL_ACCEPT')
        self.assertEqual(fx.check_one(fx.compose(0,0,0,(),(),APP(N,N)))['typed_certificate'],'NOT_CHECKED')
    def test_work_limit(self):
        with self.assertRaises(r.Abstain): n.verify(r.canonical(next(fx.positive())[1]),limit=1)
    def test_output_forgery(self):
        orig=c.parallel
        def forged(t,images,w,depth=0): return Z if t==V(0) else orig(t,images,w,depth)
        q=fx.compose(1,1,1,(V(0),),(V(0),),V(0))
        with patch.object(c,'parallel',forged),self.assertRaises(r.Failure): n.verify(r.canonical(q))
    def test_missing_fields(self):
        q=next(fx.positive())[1]; del q['tau']
        with self.assertRaises(r.Failure): n.verify(r.canonical(q))
    def test_extra_fields(self):
        q=next(fx.positive())[1]; q['accepted']=True
        with self.assertRaises(r.Failure): n.verify(r.canonical(q))
    def test_duplicate(self):
        q=r.canonical(next(fx.positive())[1]); q=q[:-1]+b',"version":"0.8.2"}'
        with self.assertRaises(r.Failure): n.verify(q)
    def test_wrong_version(self):
        q=next(fx.positive())[1]; q['version']='0.8.1'
        with self.assertRaises(r.Failure): n.verify(r.canonical(q))
    def test_boolean_index(self):
        q=fx.compose(1,1,1,(V(True),),(V(0),),V(0))
        with self.assertRaises(r.Failure): n.verify(r.canonical(q))
    def test_nonfinite(self):
        with self.assertRaises(r.Failure): n.verify(b'{"n":NaN}')
    def test_user_constant(self):
        q=fx.compose(0,0,0,(),(),('c','evil'))
        with self.assertRaises(r.Failure): n.verify(r.canonical(q))
    def test_input_limit(self):
        with self.assertRaises(r.Abstain): n.verify(b' '* (n.MAX_INPUT+1))
    def test_binder_bound(self):
        q=fx.beta(64,0,(Z,)*64,Z,V(0))
        with self.assertRaises(r.Abstain): n.verify(r.canonical(q))
    def test_source_reproducible(self):
        self.assertEqual(au.source_bytes(),(H/'SeedLean082_NaturalityAudit.lean').read_bytes())
        self.assertEqual(len(au.THEOREMS),len(set(au.THEOREMS)))
        self.assertEqual(au.counts()['baseline_theorems'],79)
    def test_native_missing(self):
        with self.assertRaises(r.Abstain): au.native('not-a-real-lean-082')
    def test_native_warning(self):
        with self.assertRaises(r.Failure): au.validate_native(0,b'warning: bogus',b'')
    def test_native_nonzero(self):
        with self.assertRaises(r.Failure): au.validate_native(1,b'',b'')
    def test_native_sorry(self):
        with self.assertRaises(r.Failure): au.validate_native(0,b'sorryAx',b'')
    def test_native_markers_only(self):
        with self.assertRaises(r.Failure): au.validate_native(0,'\n'.join(x for x in au.audit_names() if x.startswith('SEEDLEAN')).encode(),b'')
    def test_native_resource(self):
        with self.assertRaises(r.Abstain): au.validate_native(1,b'heartbeat',b'')
    def test_native_baseline_only(self):
        rec=au.historical.read_pinned(au.historical.RECEIPT,au.historical.RECEIPT_SHA)
        with self.assertRaises(r.Failure): au.validate_native(0,rec['stdout_utf8'].encode(),rec['stderr_utf8'].encode())

# Separate regression test identities for each adversarial and seeded batch.
def negative_test(q):
    def run(self):
        with self.assertRaises((r.Failure,r.Abstain)): n.verify(r.canonical(q))
    return run
for name,q in fx.negative(): setattr(NaturalityTests,'test_negative_'+name,negative_test(q))
def seed_test(seed):
    def run(self):
        for name,q in fx.seeded(8):
            if name.startswith(str(seed)+'_'): fx.check_one(q)
    return run
for seed in range(101,110): setattr(NaturalityTests,'test_seed_'+str(seed),seed_test(seed))
if __name__=='__main__': unittest.main()
