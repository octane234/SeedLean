"""Check additive repair, unchanged fixtures, strict gate; not a Lean proof run."""
import copy,unittest
from pathlib import Path
import subject_audit_lift_hotfix089 as a
import seedlean_refine as r
class LiftRepairTests(unittest.TestCase):
    def test_exact_delta(self):
        spec=(a.H/a.base.SPEC).read_bytes()
        corrected=(a.H/a.SPEC).read_bytes()
        self.assertEqual(a.delta(spec),corrected)
        self.assertEqual(corrected.count(b'rw [ia c, Nat.add_assoc d c 1, ib (c + 1)]'),2)
        self.assertEqual(corrected.replace(a.NEW,a.OLD,1).replace(b'set_option pp.width 240\n',b'',1),spec)
    def test_reject_wrong_anchor(self):
        spec=(a.H/a.base.SPEC).read_bytes()
        with self.assertRaises(r.Failure):a.delta(spec.replace(a.OLD,b''))
    def test_unchanged_fixture_sources(self):
        old,old_st=a.base.verify_plan();new,new_st=a.verify_plan()
        self.assertEqual(old_st[1:],new_st[1:])
        self.assertEqual(old['counts'],new['counts'])
        self.assertEqual(old_st[0]['expected'],new_st[0]['expected'])
        self.assertNotEqual(old_st[0]['source'],new_st[0]['source'])
        self.assertEqual(new['previous_plan_sha256'],r.sha(r.canonical(old)))
    def test_original_plan_rejected(self):
        new,st=a.verify_plan();old,_=a.base.verify_plan()
        rec=dict(plan=old,lean_version=a.base.prior.LEAN,lean_executable_sha256='0'*64,
                 subject_core_sha256='0'*64,stages=[],axioms={},total_native_elapsed_s=0,**a.base.NATIVE_FIELDS)
        with self.assertRaises(r.Failure):a.base.evidence(rec,new,st)
    def test_sorryAx_and_nonzero_reject(self):
        _,st=a.verify_plan();expected=st[0]['expected']
        text='\n'.join([f"'{n}' does not depend on any axioms" for n in expected[:-1]]+[expected[-1]]).encode()
        # Synthetic parser unit test, never a native receipt.
        self.assertEqual(len(a.base.old.parse_log(0,text,b'',expected)),28)
        for rc,o,e in [(1,text,b''),(0,text,b'error: unsolved goals'),(0,text,b'warning: broken'),
            (0,text.replace(b'does not depend on any axioms',b'depends on axioms: [sorryAx]',1),b'')]:
            with self.assertRaises(r.Failure):a.base.old.parse_log(rc,o,e,expected)
    def test_pending(self):
        self.assertEqual(a.check()['native_subject_specification'],'UNVERIFIED')
if __name__=='__main__':unittest.main()
