import unittest,copy,re
from pathlib import Path
from unittest.mock import patch
import parallel_audit_hotfix087 as h
import parallel_audit as a
import seedlean_refine as r
H=Path(__file__).resolve().parent
class HotfixTests(unittest.TestCase):
    def test_only_core_changed(self):
        old,st=a.plan();new,ns=h.plan()
        self.assertEqual(st[1:],ns[1:])
        self.assertEqual(st[0]['expected'],ns[0]['expected'])
        self.assertEqual(old['counts'],new['counts'])
        self.assertNotEqual(old['source_sha256'],new['source_sha256'])
        self.assertEqual(new['previous_plan_sha256'],r.sha(r.canonical(old)))
    def test_unique_repair(self):
        orig=(H/h.ORIGINAL_SPEC).read_bytes()
        corrected=(H/h.CORRECTED_SPEC).read_bytes()
        self.assertEqual(h.delta(orig),corrected)
        self.assertEqual(corrected.replace(h.NEW1,h.OLD1).replace(h.NEW2,h.OLD2),orig)
        for old,new in ((h.OLD1,h.NEW1),(h.OLD2,h.NEW2)):
            self.assertEqual(old.split(b':= by')[0],new.split(b':= by')[0])
            self.assertEqual(orig.count(old),1)
    def test_repair_fail_closed(self):
        with self.assertRaises(r.Failure):h.delta(b'')
        with self.assertRaises(r.Failure):h.delta(h.OLD1+h.OLD1+h.OLD2)
    def test_native_uses_corrected_plan(self):
        saved=a.plan
        with patch.object(a,'native',side_effect=lambda *args: a.plan()[0]):
            result=h.native('lean',1800,Path('x'),Path('y'))
            self.assertEqual(result,h.plan()[0])
        self.assertIs(a.plan,saved)
    def test_probe_uses_corrected_spec(self):
        saved=a.SPEC
        with patch.object(a,'proof_probe',side_effect=lambda *args:a.SPEC):
            self.assertEqual(h.probe('lean',1800,Path('x')),h.CORRECTED_SPEC)
        self.assertEqual(a.SPEC,saved)
    def test_reject_sorry(self):
        with self.assertRaises(r.Failure):a.parse_log(0,b"'SeedLeanFormal.Parallel087.bd_reduces_raw' depends on axioms: [sorryAx]",b'', ['SeedLeanFormal.Parallel087.bd_reduces_raw'])
    def test_incomplete_receipt_reject(self):
        m,st=h.plan()
        with self.assertRaises(r.Failure):a.evidence(dict(plan=m,lean_version='Lean (version 4.36.0,',core_olean_sha256='0'*64,stages=[]),m,st)
if __name__=='__main__':unittest.main()
