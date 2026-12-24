import unittest
from pathlib import Path
import inversion_audit as b
import inversion_audit_hotfix085 as h
import seedlean_refine as r
import verify_inversion_benchmark085 as bm

class InversionHotfixTests(unittest.TestCase):
    def test_scope(self):
        old,prev=h.ORIGINAL_PLAN();new,stages=h.plan()
        self.assertEqual(prev[1:],stages[1:])
        self.assertEqual(old['stages'][1:],new['stages'][1:])
        self.assertEqual(h.delta(prev[0]['source']),stages[0]['source'])
        self.assertNotEqual(old['stages'][0]['source_sha256'],new['stages'][0]['source_sha256'])
        self.assertEqual(old['counts'],new['counts'])
        self.assertEqual(old['stages'][0]['expected'],new['stages'][0]['expected'])
        self.assertEqual(new['previous_plan_sha256'],r.sha(r.canonical(old)))
    def test_repair_guard(self):
        for data in (b'',h.OLD+h.OLD,h.NEW):
            with self.assertRaises(r.Failure):h.delta(data)
    def test_spec_exact_delta(self):
        original=(h.H/h.ORIGINAL_SPEC).read_bytes()
        repaired=(h.H/h.CORRECTED_SPEC).read_bytes()
        self.assertEqual(repaired,h.delta(original))
        self.assertEqual(repaired.replace(h.NEW,h.OLD),original)
    def test_wrong_receipt_plan(self):
        old,_=h.ORIGINAL_PLAN();new,stages=h.plan()
        with self.assertRaises(r.Failure):b.evidence({'plan':old},new,stages)
    def test_benchmark(self):
        out=bm.verify(h.H/'windows_inversion_benchmark_v085.json')
        self.assertEqual(out['consistency'],'ACCEPT')
        self.assertEqual(out['fixtures']['40']['compact_report_bytes'],643)
if __name__=='__main__':unittest.main()
