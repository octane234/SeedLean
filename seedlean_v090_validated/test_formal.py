import unittest, random, tempfile, subprocess, sys, json
from pathlib import Path
from unittest.mock import patch
import seedlean as s, seedlean_dag as d, reference_dag as rd, reference_interop as ref
import formal_model as m, formal_audit as f
HERE=Path(__file__).resolve().parent
V=s.var; N=s.const('Nat'); Z=s.const('Nat.zero')
class FormalTests(unittest.TestCase):
    def test_bound(self): self.assertTrue(m.scoped(V(2),3)); self.assertFalse(m.scoped(V(2),2))
    def test_domain_outside_binder(self): self.assertFalse(m.scoped(s.lam(V(0),V(0)),0))
    def test_body_inside_binder(self): self.assertTrue(m.scoped(s.lam(N,V(0)),0))
    def test_lift_capture(self): self.assertEqual(m.named_lift(s.lam(N,V(1)),1,2,0),s.lam(N,V(3)))
    def test_lift_cutoff(self): self.assertEqual(m.named_lift(s.app(V(0),V(1)),2,1,1),s.app(V(0),V(2)))
    def test_lift_beyond_scope(self): self.assertEqual(m.named_lift(V(0),1,4,9),V(0))
    def test_zero_lift(self): self.assertEqual(m.named_lift(s.lam(N,V(1)),1,0,0),s.lam(N,V(1)))
    def test_subst_capture(self): self.assertEqual(m.named_subst(s.lam(N,V(1)),V(0),1,0),s.lam(N,V(1)))
    def test_subst_above(self): self.assertEqual(m.named_subst(V(2),Z,2,0),V(1))
    def test_subst_below(self): self.assertEqual(m.named_subst(V(0),Z,0,1),V(0))
    def test_subst_at_depth(self): self.assertEqual(m.named_subst(V(2),V(0),1,2),V(2))
    def test_bad_scope_named(self): self.assertRaises(m.ModelError,m.named_subst,V(1),Z,0,0)
    def test_bad_argument(self): self.assertRaises(m.ModelError,m.named_subst,V(0),V(0),0,0)
    def test_duplicated_lambda_argument(self):
        t=s.app(V(0),V(0)); arg=s.lam(N,V(0)); self.assertEqual(m.named_subst(t,arg,0,0),s.app(arg,arg))
    def test_seeded_scope(self):
        for _,_,n,dep,a,c,b,x in m.vectors(12):
            self.assertEqual(m.named_subst(b,x,n,dep),s.instantiate(b,x,s.Budget(),dep))
            self.assertEqual(m.named_lift(b,n+dep+1,a,c),s.shift(b,a,c))
    def test_untyped_conversion(self):
        bad=s.app(s.lam(N,Z),V(0)); self.assertTrue(s.Kernel().equal(bad,Z)); self.assertFalse(m.scoped(bad,0))
        self.assertRaises(s.Reject,s.Kernel().add,'bad',s.Decl('def',N,bad))
    def test_full_audit(self):
        out=f.audit(8); self.assertEqual(out['theorems'],31); self.assertEqual(out['kernel_work'],21596); self.assertEqual(out['oracle_work'],27235); self.assertEqual(out['recursor_computation_checks'],20)
    def test_all_extracted(self):
        k=d.load(HERE/'arithmetic.sld')
        for n,h in f.frozen_fps().items():
            raw,q=d.pack(k,[n]); k2,o=f.check_pair(rd.read_fixture(raw)); self.assertEqual(s.statement_digest(k2,n),h); self.assertTrue(o.steps)
    def test_fixture_determinism(self): self.assertEqual(f.fixture_source(),f.fixture_source())
    def test_fixture_proof_count(self):
        text=f.fixture_source().decode(); self.assertEqual(sum(x.startswith('example :') for x in text.splitlines()),233); self.assertEqual(text.count('#print axioms SeedLeanFormal.'),len(f.THEOREMS))
    def test_lean_render_primitive(self): self.assertEqual(f.lean_term(s.const('Nat.rec.2')),'(.cn (.rec 2))')
    def test_lean_render_user(self): self.assertEqual(f.lean_term(s.const('a-b')),'(.cn (.user "a-b"))')
    def test_source_no_admissions(self):
        text=(HERE/'SeedLeanFormal.lean').read_text(encoding='utf8'); code='\n'.join(x.split('--')[0] for x in text.splitlines() if not x.startswith(('/-','Theorems','No axioms','The model')))
        import re
        self.assertIsNone(re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',code))
    def log(self): return ('\n'.join([f"'SeedLeanFormal.{n}' does not depend on any axioms" for n in f.THEOREMS]+['SEEDLEAN07_FORMAL_SPEC_COMPLETE',f.MARKER])+'\n').encode()
    def test_log_valid(self): self.assertTrue(f.validate_formal_log(0,self.log(),b''))
    def test_log_standard_axioms(self): self.assertTrue(f.validate_formal_log(0,self.log().replace(b'does not depend on any axioms',b'depends on axioms: [propext, Classical.choice, Quot.sound]',1),b''))
    def test_log_missing(self): self.assertRaises(f.Failure,f.validate_formal_log,0,f.MARKER.encode(),b'')
    def test_log_reordered(self):
        l=self.log().splitlines(); l[0],l[1]=l[1],l[0]; self.assertRaises(f.Failure,f.validate_formal_log,0,b'\n'.join(l),b'')
    def test_log_duplicate(self): self.assertRaises(f.Failure,f.validate_formal_log,0,self.log()+f.MARKER.encode(),b'')
    def test_log_nonzero(self): self.assertRaises(f.Failure,f.validate_formal_log,1,self.log(),b'')
    def test_log_error(self): self.assertRaises(f.Failure,f.validate_formal_log,0,self.log(),b'x.lean:1:1: error: problem')
    def test_log_warning(self): self.assertRaises(f.Failure,f.validate_formal_log,0,self.log(),b'x.lean:1:1: warning: problem')
    def test_log_sorry(self): self.assertRaises(f.Failure,f.validate_formal_log,0,self.log().replace(b'does not depend on any axioms',b'depends on axioms: [sorryAx]',1),b'')
    def test_log_unknown_axiom(self): self.assertRaises(f.Failure,f.validate_formal_log,0,self.log().replace(b'does not depend on any axioms',b'depends on axioms: [evil]',1),b'')
    def test_log_timeout(self): self.assertRaises(f.Abstain,f.validate_formal_log,1,b'',b'maximum number of heartbeats')
    def test_missing_native(self):
        with patch.object(f.shutil,'which',return_value=None): self.assertRaises(f.Abstain,f.native)
    def test_native_receipt_not_written(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'receipt.json'; r=subprocess.run([sys.executable,str(HERE/'formal_audit.py'),'native','--lean-exe','__missing_lean__','--receipt',str(p)],capture_output=True)
            self.assertEqual(r.returncode,2); self.assertFalse(p.exists())
    def test_simple_model(self):
        for _,_,a,t,wrong in m.simple_vectors(4):
            self.assertEqual(m.simple_infer(t),a); self.assertNotEqual(a,wrong)
    def test_simple_bad_application(self): self.assertIsNone(m.simple_infer(('app',('zero',),('zero',))))
    def test_simple_free_var(self): self.assertIsNone(m.simple_infer(('v',0)))
    def test_simple_dependent_not_supported(self): self.assertRaises(m.ModelError,m.simple_infer,('pi',m.TN,m.TN))
    def test_contract_limit(self): self.assertRaises(f.Failure,f.audit,0)
if __name__=='__main__': unittest.main()
