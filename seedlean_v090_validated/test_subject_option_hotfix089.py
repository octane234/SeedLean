"""Exact one-line delta and fail-closed native audit checks."""
import unittest
import subject_audit_option_hotfix089 as a
import seedlean_refine as r
class OptionRemovalTests(unittest.TestCase):
    def test_exact_delta(self):
        old=(a.H/a.previous.SPEC).read_bytes();fixed=(a.H/a.SPEC).read_bytes()
        self.assertEqual(fixed,a.delta(old))
        self.assertEqual(len(old)-len(fixed),len(a.OPTION))
        self.assertNotIn(a.OPTION,fixed)
        self.assertEqual(fixed.count(b'rw [ia c, Nat.add_assoc d c 1, ib (c + 1)]'),2)
    def test_missing_option_rejected(self):
        with self.assertRaises(r.Failure):a.delta((a.H/a.SPEC).read_bytes())
    def test_unchanged_stages(self):
        old,os=a.previous.verify_plan();new,ns=a.verify_plan()
        self.assertEqual(os[1:],ns[1:])
        self.assertEqual(os[0]['expected'],ns[0]['expected'])
        self.assertEqual(old['counts'],new['counts'])
        self.assertEqual(a.delta(os[0]['source']),ns[0]['source'])
    def test_unknown_option_rejects(self):
        _,st=a.verify_plan();expected=st[0]['expected']
        # Synthetic test log, not evidence of native execution.
        text='\n'.join([f"'{n}' does not depend on any axioms" for n in expected[:-1]]+[expected[-1]]).encode()
        self.assertEqual(len(a.base.old.parse_log(0,text,b'',expected)),28)
        for rc,o,e in [(1,text,b''),(0,text,b"SubjectCore.lean:319:0: error: Unknown option 'pp.width'"),
          (0,text.replace(b'does not depend on any axioms',b'depends on axioms: [sorryAx]',1),b'')]:
            with self.assertRaises(r.Failure):a.base.old.parse_log(rc,o,e,expected)
    def test_pending(self):self.assertEqual(a.check()['native_subject_specification'],'UNVERIFIED')
if __name__=='__main__':unittest.main()
