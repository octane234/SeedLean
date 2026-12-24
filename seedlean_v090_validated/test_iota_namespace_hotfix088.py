import unittest,re
from pathlib import Path
from unittest.mock import patch
import iota_audit_namespace_hotfix088 as h
import iota_audit as a
import seedlean_refine as r
class NamespaceHotfixTests(unittest.TestCase):
    def test_namespace_only(self):
        orig=(h.H/a.SPEC).read_bytes();fixed=(h.H/h.SPEC).read_bytes()
        self.assertEqual(h.delta(orig),fixed)
        rev=fixed
        for name in h.NAMES:rev=rev.replace(h.QUAL+name,name)
        rev=rev.replace(h.QUAL,b'Parallel087.')
        rev=rev.replace(b'set_option autoImplicit false',h.OLD_OPEN+b'set_option autoImplicit false',1)
        self.assertEqual(rev,orig)
    def test_native_plan_binding(self):
        m,prev=a.plan();n,st=h.plan()
        self.assertEqual(prev[1:],st[1:])
        self.assertEqual(prev[0]['expected'],st[0]['expected'])
        self.assertEqual(m['counts'],n['counts'])
        self.assertEqual(n['previous_plan_sha256'],r.sha(r.canonical(m)))
        self.assertNotEqual(m['source_sha256'],n['source_sha256'])
    def test_probe_inventory(self):
        src,exp=h.probe_source()
        self.assertTrue(src.startswith(b'import BinderCore\n'+(h.H/h.SPEC).read_bytes()))
        self.assertEqual(src.count(b'example : '),175)
        self.assertEqual(len(exp),212)
        self.assertEqual(len([x for x in exp if x.startswith('SeedLeanFormal.Iota088.')]),35)
        self.assertEqual(exp[-1],a.FINAL)
    def test_repair_fails_closed(self):
        with self.assertRaises(r.Failure):h.delta(b'')
        with self.assertRaises(r.Failure):h.delta((h.H/h.SPEC).read_bytes())
    def test_native_uses_bound_plan(self):
        original=a.plan
        with patch.object(a,'native',side_effect=lambda *args:a.plan()[0]):
            self.assertEqual(h.native('lean',3600,Path('state'),Path('receipt')),h.plan()[0])
        self.assertIs(a.plan,original)
    def test_strict_parser(self):
        for rc,msg in [(1,b''),(0,b'error: ambiguous identifier'),(0,b'warning: invalid'),(0,b'sorryAx')]:
            with self.assertRaises(r.Failure):a.parse_log(rc,msg,b'',[])
if __name__=='__main__':unittest.main()
