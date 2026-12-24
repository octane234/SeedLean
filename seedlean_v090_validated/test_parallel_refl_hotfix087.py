import unittest, difflib, copy
from pathlib import Path
from unittest.mock import patch
import parallel_audit_refl_hotfix087 as h
import parallel_audit as a
import seedlean_refine as r

class ReflHotfixTests(unittest.TestCase):
    def test_exact_diagnostic_repair(self):
        m,p=h.prior.plan();n,s=h.plan()
        before=p[0]['source'].splitlines();after=s[0]['source'].splitlines()
        changes=[i+1 for i,(x,y) in enumerate(zip(before,after)) if x!=y]
        self.assertEqual(changes,[4642,4649,4655,4667,4922])
        self.assertEqual(len(before),len(after))
        for i in changes:self.assertEqual(after[i-1],before[i-1].replace(b'| refl t =>',b'| refl =>'))
        self.assertEqual(p[1:],s[1:]);self.assertEqual(m['counts'],n['counts'])
        self.assertEqual(p[0]['expected'],s[0]['expected'])
    def test_full_source_matches(self):
        for src,dst in [(h.prior.CORRECTED_FULL,h.FULL),(h.prior.CORRECTED_SPEC,h.SPEC)]:
            b=(h.H/src).read_bytes();c=(h.H/dst).read_bytes()
            self.assertEqual(h.delta(b),c)
            self.assertEqual(len(b)-len(c),10)
            self.assertEqual(c.count(b'| refl t =>'),b.count(b'| refl t =>')-5)
    def test_delta_fails_closed(self):
        with self.assertRaises(r.Failure):h.delta(b'')
        with self.assertRaises(r.Failure):h.delta((h.H/h.SPEC).read_bytes())
    def test_native_uses_bound_plan(self):
        original=a.plan
        with patch.object(a,'native',side_effect=lambda *args:a.plan()[0]):
            self.assertEqual(h.native('lean',1800,Path('state'),Path('rec')),h.plan()[0])
        self.assertIs(a.plan,original)
    def test_probe_uses_repaired_spec(self):
        original=a.SPEC
        with patch.object(a,'proof_probe',side_effect=lambda *args:a.SPEC):
            self.assertEqual(h.probe('lean',1800,Path('state')),h.SPEC)
        self.assertEqual(a.SPEC,original)
    def test_diagnostic_gate_unchanged(self):
        for msg in (b'BinderCore.lean:4642:2: error: Too many variable names',b'BinderCore.lean:4642:2: warning: test',b'sorryAx'):
            with self.assertRaises(r.Failure):a.parse_log(0,msg,b'',[])
        with self.assertRaises(r.Failure):a.parse_log(1,b'',b'',[])

if __name__=='__main__':unittest.main()
