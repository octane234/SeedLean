import json
import unittest
from pathlib import Path
from unittest.mock import patch
import seedlean_context as c
import context_fixtures as fx
import context_audit as audit
import seedlean_dependent as d
import seedlean_refine as r
import seedlean as s
import formal_model as model
import verify_native_receipt_v080 as historical
from dependent_fixtures import N,Z,S,U,V,APP,LAM,PI

H=Path(__file__).resolve().parent

def verify(q,**kw): return c.verify(r.canonical(q),**kw)

def receipt_log():
    rec=json.loads((H/historical.RECEIPT).read_bytes())
    lines=rec['stdout_utf8'].splitlines()
    lines.extend(f"'SeedLeanFormal.Context081.{n}' depends on axioms: [propext, Quot.sound]" for n in audit.THEOREMS)
    lines.extend([audit.SPEC,audit.FIXTURES])
    return lines

def as_log(lines=None): return ('\n'.join(receipt_log() if lines is None else lines)+'\n').encode()

class Context081Tests(unittest.TestCase):
    def test_fixture_controls(self):
        x=fx.controls()
        self.assertEqual((x['positive_cases'],x['negative_cases'],x['named_syntax_cases']),(121,11,288))
    def test_dependent_close(self):
        q=fx.mapping((V(0),U),(),(Z,N),V(0),V(1))
        x=verify(q)
        self.assertEqual((x['mapped_term'],x['mapped_type']),(Z,N))
    def test_dependent_weakening(self):
        q=fx.mapping((V(0),U),(N,V(0),U),(V(1),V(2)),V(0),V(1))
        x=verify(q)
        self.assertEqual((x['mapped_term'],x['mapped_type']),(V(1),V(2)))
    def test_capture_avoiding(self):
        q=fx.beta((N,),N,LAM(N,LAM(N,V(2))),PI(N,PI(N,N)),V(0))
        self.assertEqual(verify(q)['mapped_term'],LAM(N,LAM(N,V(2))))
    def test_parallel_not_sequential(self):
        t=APP(V(0),V(1))
        self.assertEqual(c.mapped(t,(V(1),V(0)),2,2,d.Work()),APP(V(1),V(0)))
    def test_head_substitution_independent(self):
        for seed,j,n,depth,amt,cut,body,arg in model.vectors(16):
            images=(arg,)+tuple(V(i) for i in range(n))
            # protected local binders are represented by lambda wrappers here
            t=body
            for _ in range(depth): t=LAM(N,t)
            x=c.mapped(t,images,n+1,n,d.Work())
            self.assertEqual(x,d.subst(t,arg,0,d.Work()))
    def test_tail_lift_cancel(self):
        for seed,j,n,depth,amt,cut,body,arg in model.vectors(16):
            w=d.Work()
            self.assertEqual(d.subst(d.lift(body,1,cut,w),arg,cut,w),body)
    def test_identity_reuses_unchanged_nodes(self):
        t=LAM(N,V(0))
        self.assertIs(c.parallel(t,(),d.Work()),t)
    def test_scope_only_context_fails(self):
        with self.assertRaises(r.Abstain): verify(fx.mapping((Z,),(),(Z,),V(0),Z))
    def test_all_images_checked_even_unused(self):
        with self.assertRaises(r.Abstain): verify(fx.mapping((N,),(),(N,),Z,N))
    def test_context_collision(self):
        a=fx.mapping((N,),(),(Z,),V(0),N)
        b=fx.mapping((U,),(),(N,),V(0),U)
        self.assertNotEqual(verify(a)['mapped_sha256'],verify(b)['mapped_sha256'])
        a['images']=(N,)
        with self.assertRaises(r.Abstain): verify(a)
    def test_wrong_dependent_image(self):
        with self.assertRaises(r.Abstain): verify(fx.mapping((V(0),U),(),(N,N),V(0),V(1)))
    def test_missing_image(self):
        with self.assertRaises(r.Failure): verify(fx.mapping((N,),(),(),Z,N))
    def test_extra_image(self):
        with self.assertRaises(r.Failure): verify(fx.mapping((),(),(Z,),Z,N))
    def test_unmapped_free_variable(self):
        with self.assertRaises(r.Failure): verify(fx.mapping((),(),(),V(0),N))
    def test_bad_tail_relative_context(self):
        with self.assertRaises(r.Failure): verify(fx.mapping((U,V(0)),(),(N,Z),V(0),U))
    def test_conversion_only_boundary(self):
        from dependent_fixtures import NEEDS_CONVERSION
        k=s.Kernel(); k.check(NEEDS_CONVERSION,N)
        with self.assertRaises(r.Abstain): verify(fx.mapping((),(),(),NEEDS_CONVERSION,N))
    def test_wrong_beta_argument(self):
        with self.assertRaises(r.Abstain): verify(fx.beta((),N,V(0),N,N))
    def test_wrong_welltyped_map_detected(self):
        t=V(0); q=fx.mapping((N,),(),(Z,),t,N)
        real=c.parallel
        def wrong(t,images,w,depth=0):
            return APP(S,Z) if t==V(0) and depth==0 else real(t,images,w,depth)
        with patch.object(c,'parallel',side_effect=wrong), self.assertRaises(r.Failure): verify(q)
    def test_wrong_lift_detected(self):
        with self.assertRaises(r.Failure): c.check_lifted(V(0),V(0),1,d.Work())
    def test_protected_binder_detected(self):
        with self.assertRaises(r.Failure): c.check_parallel(LAM(N,V(0)),LAM(N,V(1)),(),d.Work())
    def test_independent_kernel_disagreement(self):
        q=fx.mapping((N,),(),(Z,),V(0),N)
        with patch.object(c.Dual,'at',side_effect=s.Reject('mismatch')),self.assertRaises(r.Failure): verify(q)
    def test_independent_budget_exhaustion(self):
        q=fx.mapping((N,),(),(Z,),V(0),N)
        with patch.object(c.Dual,'at',side_effect=s.Reject('oracle budget exhausted')),self.assertRaises(r.Abstain): verify(q)
    def test_work_abstain(self):
        with self.assertRaises(r.Abstain): verify(fx.mapping((N,),(),(Z,),V(0),N),limit=1)
    def test_context_bound(self):
        with self.assertRaises(r.Abstain): verify(fx.mapping((N,)*65,(),(Z,)*65,V(0),N))
    def test_depth_bound(self):
        t=Z
        for _ in range(101): t=APP(S,t)
        with self.assertRaises(r.Abstain): verify(fx.mapping((),(),(),t,N))
    def test_input_bound(self):
        with self.assertRaises(r.Abstain): c.verify(b' '*(c.MAX_INPUT+1))
    def test_bool_index(self):
        with self.assertRaises(r.Failure): verify(fx.mapping((N,),(),(Z,),('v',True),N))
    def test_unknown_constant(self):
        with self.assertRaises(r.Failure): verify(fx.mapping((),(),(),('c','unknown'),N))
    def test_duplicate_json(self):
        with self.assertRaises(r.Failure): c.verify(b'{"version":"0.8.1","version":"0.8.1"}')
    def test_nonfinite_json(self):
        with self.assertRaises(r.Failure): c.verify(b'{"version":NaN}')
    def test_extra_fields(self):
        q=fx.mapping((),(),(),Z,N); q['accepted']=True
        with self.assertRaises(r.Failure): verify(q)
    def test_compact_digest(self):
        q=fx.beta((),U,LAM(V(0),V(0)),PI(V(0),V(1)),N)
        a,b=verify(q),verify(q,compact=True)
        self.assertNotIn('mapped_term',b); self.assertNotIn('mapped_type',b)
        self.assertEqual(a['mapped_sha256'],b['mapped_sha256'])
        out=r.canonical([a['mapped_term'],a['mapped_type']])
        self.assertEqual((r.sha(out),len(out)),(b['mapped_sha256'],b['mapped_output_bytes']))
    def test_output_hash_work_limit(self):
        with self.assertRaises(r.Abstain): c.output_digest(Z,N,d.Work(1))
    def test_source_baseline_identity(self):
        src=audit.source_bytes()
        self.assertEqual(src[:historical.SOURCE_BYTES],(H/'SeedLean080_DependentAudit.lean').read_bytes())
        self.assertEqual(src,(H/'SeedLean081_ContextAudit.lean').read_bytes())
        self.assertEqual(audit.counts()['new_examples'],204)
    def test_native_success_simulated(self):
        self.assertEqual(len(audit.validate_native(0,as_log(),b'')),79)
    def test_native_omission(self):
        with self.assertRaises(r.Failure): audit.validate_native(0,as_log(receipt_log()[:-3]+receipt_log()[-2:]),b'')
    def test_native_forged_markers(self):
        with self.assertRaises(r.Failure): audit.validate_native(0,(audit.SPEC+'\n'+audit.FIXTURES).encode(),b'')
    def test_native_baseline_axiom_drift(self):
        with self.assertRaises(r.Failure): audit.validate_native(0,as_log().replace(b'[propext]',b'[Quot.sound]',1),b'')
    def test_native_sorryAx(self):
        with self.assertRaises(r.Failure): audit.validate_native(0,as_log().replace(b'propext',b'sorryAx',1),b'')
    def test_native_extra_axiom(self):
        with self.assertRaises(r.Failure): audit.validate_native(0,as_log().replace(b'propext',b'customAxiom',1),b'')
    def test_native_duplicate(self):
        ls=receipt_log(); ls.insert(1,ls[0])
        with self.assertRaises(r.Failure): audit.validate_native(0,as_log(ls),b'')
    def test_native_reorder(self):
        ls=receipt_log(); ls[0],ls[1]=ls[1],ls[0]
        with self.assertRaises(r.Failure): audit.validate_native(0,as_log(ls),b'')
    def test_native_nonzero(self):
        with self.assertRaises(r.Failure): audit.validate_native(1,as_log(),b'')
    def test_native_warning(self):
        with self.assertRaises(r.Failure): audit.validate_native(0,as_log(),b'warning: diagnostic')
    def test_native_missing(self):
        with self.assertRaises(r.Abstain): audit.native(exe='seedlean081_missing_lean',timeout=10)
    def test_native_resource_exhaustion(self):
        with self.assertRaises(r.Abstain): audit.validate_native(1,b'heartbeat limit',b'')
    def test_native_wrong_version(self):
        with patch.object(audit.shutil,'which',return_value='mock'),patch.object(audit.direct,'process',return_value=(0,b'Lean (version 4.37.0, mock)',b'')):
            with self.assertRaises(r.Abstain): audit.native(timeout=10)

if __name__=='__main__': unittest.main()
