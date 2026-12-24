import unittest,json
from pathlib import Path
from unittest.mock import patch
import seedlean_binder as b
import seedlean_context as c
import seedlean_dependent as d
import seedlean_refine as r
import binder_fixtures as fx
import binder_audit as au
from dependent_fixtures import V,N,Z,S,U,APP,LAM,PI
H=Path(__file__).resolve().parent

class BinderTests(unittest.TestCase):
    def test_controls(self):
        result=fx.controls()
        self.assertEqual(result['typed_positive_counts'],{'beta':39,'extend':39,'renaming':40,'weakening':40})
        self.assertEqual(result['named_extension_cases'],216)
        self.assertEqual(len(result['negative_cases']),14)
    def test_dependent_weakening(self):
        x=fx.check_one(fx.weakening((V(0),U),V(1),V(0),V(1)))
        self.assertEqual((x['term'],x['type']),(V(1),V(2)))
    def test_dependent_extension(self):
        x=fx.check_one(fx.extend((V(0),U),(N,),(V(0),N),V(1),V(1),V(2)))
        self.assertEqual((x['term'],x['type'],x['images']),(V(1),N,(V(0),V(1),N)))
    def test_protected_binder(self):
        im=(LAM(N,V(1)),)
        out=b.extend_direct(im,1,1,3,d.Work())
        self.assertEqual(out,(V(0),V(1),V(2),LAM(N,V(4))))
    def test_zero_extension(self):
        im=(V(0),N)
        self.assertEqual(b.extend_direct(im,2,1,0,d.Work()),im)
    def test_contraction(self):
        out=fx.check_one(fx.rename((N,N),(N,),(V(0),V(0)),V(1),N))
        self.assertEqual(out['term'],V(0))
    def test_exact_not_convertible_renaming(self):
        # A beta-convertible type is not literal equality of lookup types.
        a=APP(LAM(U,V(0)),N)
        q=fx.rename((N,),(a,),(V(0),),Z,N)
        with self.assertRaises(r.Failure): b.verify(r.canonical(q))
    def test_compact(self):
        q=r.canonical(next(fx.positive())[1]); full=b.verify(q); compact=b.verify(q,compact=True)
        self.assertEqual({k:full[k] for k in compact},compact)
    def test_work_limit(self):
        with self.assertRaises(r.Abstain): b.verify(r.canonical(next(fx.positive())[1]),limit=1)
    def test_context_cap(self):
        q=fx.weakening((N,)*64,N,Z,N)
        with self.assertRaises(r.Abstain): b.verify(r.canonical(q))
    def test_extension_scope(self):
        with self.assertRaises(r.Failure): b.extend_direct((V(1),),1,1,2,d.Work())
    def test_extension_count(self):
        with self.assertRaises(r.Failure): b.extend_direct((),1,1,2,d.Work())
    def test_extension_budget(self):
        with self.assertRaises(r.Abstain): b.extend_direct((N,),1,1,64,d.Work())
    def test_noninteger_depth(self):
        with self.assertRaises(r.Failure): b.extend_direct((N,),1,1,True,d.Work())
    def test_forged_lift(self):
        with patch.object(d,'lift',lambda t,*a:t):
            with self.assertRaises(r.Failure): b.extend_direct((V(0),),1,1,1,d.Work())
    def test_wrong_version(self):
        q=next(fx.positive())[1]; q['version']='0.8.2'
        with self.assertRaises(r.Failure): b.verify(r.canonical(q))
    def test_extra_key(self):
        q=next(fx.positive())[1]; q['accepted']=True
        with self.assertRaises(r.Failure): b.verify(r.canonical(q))
    def test_missing_key(self):
        q=next(fx.positive())[1]; del q['term']
        with self.assertRaises(r.Failure): b.verify(r.canonical(q))
    def test_duplicate_key(self):
        q=r.canonical(next(fx.positive())[1])
        with self.assertRaises(r.Failure): b.verify(q[:-1]+b',"version":"0.8.3"}')
    def test_bad_mode_shape(self):
        with self.assertRaises(r.Failure): b.verify(b'{"mode":[]}')
    def test_nonfinite(self):
        with self.assertRaises(r.Failure): b.verify(b'{"v":NaN}')
    def test_boolean_index(self):
        q=fx.rename((N,),(N,),(V(True),),V(0),N)
        with self.assertRaises(r.Failure): b.verify(r.canonical(q))
    def test_input_bytes(self):
        with self.assertRaises(r.Abstain): b.verify(b' '* (b.MAX_INPUT+1))
    def test_source_reproducibility(self):
        self.assertEqual(au.source_bytes(),(H/'SeedLean083_BinderAudit.lean').read_bytes())
        self.assertEqual(au.counts()['baseline_theorems'],115)
        self.assertEqual(len(au.THEOREMS),len(set(au.THEOREMS)))
    def test_native_missing(self):
        with self.assertRaises(r.Abstain): au.native('not-a-real-lean-083')
    def test_native_diagnostic(self):
        with self.assertRaises(r.Failure): au.validate_native(0,b'warning: injected',b'')
    def test_native_sorry(self):
        with self.assertRaises(r.Failure): au.validate_native(0,b'sorryAx',b'')
    def test_native_nonzero(self):
        with self.assertRaises(r.Failure): au.validate_native(1,b'',b'')
    def test_native_marker_only(self):
        with self.assertRaises(r.Failure): au.validate_native(0,'\n'.join(x for x in au.audit_names() if x.startswith('SEEDLEAN')).encode(),b'')
    def test_native_baseline_only(self):
        rec=au.historical.read_pinned(au.historical.RECEIPT,au.historical.RECEIPT_SHA)
        with self.assertRaises(r.Failure): au.validate_native(0,rec['stdout_utf8'].encode(),rec['stderr_utf8'].encode())
    def test_native_resource(self):
        with self.assertRaises(r.Abstain): au.validate_native(1,b'heartbeat',b'')

def negative_test(q):
    def run(self):
        with self.assertRaises((r.Failure,r.Abstain)): b.verify(r.canonical(q))
    return run
for name,q in fx.negative(): setattr(BinderTests,'test_negative_'+name,negative_test(q))
def seed_test(seed):
    def run(self):
        for name,q in fx.seeded(3):
            if name.startswith(str(seed)+'_'): fx.check_one(q)
        for s,j,ns,nt,depth,images in fx.syntax_cases(8):
            if s==seed: fx.syntax_one(ns,nt,depth,images)
    return run
for seed in range(101,110): setattr(BinderTests,'test_seed_'+str(seed),seed_test(seed))
if __name__=='__main__': unittest.main()
