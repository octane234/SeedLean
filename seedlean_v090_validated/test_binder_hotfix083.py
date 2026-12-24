import copy, unittest
from pathlib import Path
import binder_audit_hotfix as h
import binder_audit as a
import seedlean_refine as r
import verify_binder_evidence_hotfix083 as ev

class HotfixTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.meta,cls.stages=h.plan()
    def test_exact_delta(self):
        old=(h.H/a.EXT).read_bytes()
        self.assertEqual(old.count(h.OLD),1)
        self.assertEqual(old.replace(h.OLD,h.NEW),(h.H/h.CORRECTED).read_bytes())
    def test_partition_fixture_bytes(self):
        lines=a.fixture_source().splitlines(keepends=True)
        examples=b''.join(x for x in lines if x.startswith((b'example : ',b'  exact ',b'    (exactAt_sound')))
        actual=b''.join(x for s in self.stages[1:] for x in s['source'].splitlines(keepends=True)
                        if x.startswith((b'example : ',b'  exact ',b'    (exactAt_sound')))
        self.assertEqual(examples,actual)
        self.assertEqual(sum(s['examples'] for s in self.stages[1:]),524)
        self.assertEqual(sum(s['examples'] for s in self.stages),1431)
    def test_prior_core_audits(self):
        self.assertEqual(self.stages[0]['expected'],a.audit_names()[:-1])
        self.assertEqual(len([n for n in self.stages[0]['expected'] if n.startswith('SeedLeanFormal.')]),150)
    def test_probe_not_accept(self):
        with self.assertRaises(r.Failure):
            h.parse_log(0,(h.H/'binder_proof_probe.txt').read_text(encoding='utf-16').encode(),b'',self.stages[0]['expected'])
    def test_markers_only_not_core(self):
        with self.assertRaises(r.Failure):
            h.parse_log(0,b'SEEDLEAN083_BINDER_SPEC_COMPLETE\n',b'',self.stages[0]['expected'])
    def test_no_diagnostics(self):
        with self.assertRaises(r.Failure):
            h.parse_log(0,b'file:1:2: warning: warning\nOK',b'',[])
    def test_disallowed_axiom(self):
        with self.assertRaises(r.Failure):
            h.parse_log(0,b"'SeedLeanFormal.foo' depends on axioms: [axiomX]",b'', ['SeedLeanFormal.foo'])
    def test_unknown_marker(self):
        with self.assertRaises(r.Failure):
            h.parse_log(0,b'SEEDLEAN_SURPRISE',b'',[])
    def test_repeated_marker(self):
        with self.assertRaises(r.Failure):
            h.parse_log(0,b'SEEDLEAN_TEST\nSEEDLEAN_TEST',b'', ['SEEDLEAN_TEST'])
    def test_nonzero_marker(self):
        with self.assertRaises(r.Failure):
            h.parse_log(1,b'SEEDLEAN_TEST',b'', ['SEEDLEAN_TEST'])
    def test_sorryax_rejected(self):
        with self.assertRaises(r.Failure):
            h.parse_log(0,b"'SeedLeanFormal.foo' depends on axioms: [sorryAx]",b'', ['SeedLeanFormal.foo'])
    def test_controls_valid_batch_parser(self):
        # Synthetic unit test only, deliberately not a native receipt.
        stage=self.stages[-1];log='\n'.join(stage['expected']).encode()
        self.assertEqual(h.parse_log(0,log,b'',stage['expected']),{})
        with self.assertRaises(r.Failure):
            h.parse_log(0,b'\n'.join(log.splitlines()[:-1]),b'',stage['expected'])
    def test_partial_receipt_rejected(self):
        with self.assertRaises(r.Failure):
            h.evidence(dict(plan=self.meta,lean_version='Lean (version 4.36.0, synthetic)',core_olean_sha256='0'*64,stages=[]),self.meta,self.stages)
    def test_benchmark_and_probe(self):
        x=ev.verify();self.assertEqual(x['probe']['native_status'],'REJECT')
        self.assertEqual(x['benchmark']['consistency'],'ACCEPT')
        self.assertEqual(x['native_binder_specification'],'UNVERIFIED')
