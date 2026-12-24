import json, random, tempfile, unittest, zlib, subprocess, sys
from pathlib import Path
from unittest.mock import patch
import seedlean as s, seedlean_dag as d, seedlean_direct as x, seedlean_interop as b
import reference_direct as ref
from reference_interop import Oracle
HERE=Path(__file__).resolve().parent
AR=(HERE/'arithmetic.sld').read_bytes(); DEMO=(HERE/'demo.sld').read_bytes()

def transcript(lines): return ('\n'.join('Audit.lean:1:0: info: '+v for v in lines)+'\n').encode()

class DirectTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.k,cls.sel,cls.src,cls.receipt,cls.meta=x.prepare(AR)
        cls.dk,cls.ds,cls.dsrc,cls.dr,cls.dm=x.prepare(DEMO)
        cls.expected=x.expected_log(cls.dk,'shared',cls.ds)
    def test_raw_exact_windows_fixture(self):
        _,_,src,_,_=x.prepare(AR,layout='raw'); self.assertEqual(src,(HERE/'SeedLean06_RawArithmeticAudit_v2.lean').read_bytes())
    def test_frozen_fingerprints(self):
        fps=dict(line.split() for line in (HERE/'arithmetic_dag_results.txt').read_text().splitlines() if len(line.split())==2 and len(line.split()[1])==64)
        self.assertEqual(self.meta['fingerprints'],fps); self.assertEqual(len(fps),31)
    def test_full_binary_exact(self): self.assertEqual(self.sel,AR)
    def test_shared_reference(self): self.assertEqual(ref.compare(self.src,AR),557)
    def test_demo_reference(self): self.assertEqual(ref.compare(self.dsrc,DEMO),197)
    def test_dictionary_sharing(self): self.assertLess(len(self.src),len(x.raw_source(self.k))); self.assertEqual(self.meta['expanded_nodes'],1652)
    def test_all_targets(self):
        for n,h in self.meta['fingerprints'].items():
            k,raw,src,_,m=x.prepare(AR,[n]); self.assertEqual(m['fingerprints'][n],h)
            self.assertEqual(set(k.env),set(s.closure(self.k,[n]))); ref.compare(src,raw); Oracle().check_entries(list(k.env.items()))
    def test_add_comm(self):
        k,raw,src,_,m=x.prepare(AR,['add_comm']); self.assertEqual(len(k.env),9); self.assertEqual(raw,(HERE/'add_comm.sld').read_bytes()); self.assertFalse(m['full_scope']); ref.compare(src,raw)
    def test_multiple_targets_order(self):
        a=x.prepare(AR,['mul_one','add_comm']); c=x.prepare(AR,['add_comm','mul_one']); self.assertEqual(a[1:],c[1:])
    def test_unknown_target(self): self.assertRaises(s.Reject,x.prepare,AR,['nonesuch'])
    def test_duplicate_target(self): self.assertRaises(s.Reject,x.prepare,AR,['add_comm','add_comm'])
    def test_reject_unchecked_parent(self):
        k=dict(self.k.env); k['invalid']=s.Decl('def',s.const('Nat'),s.sort(0)); raw=d.encode(k)
        self.assertRaises(s.Reject,x.prepare,raw,['add_comm'])
    def test_seeded_arithmetic(self):
        for seed in range(101,110):
            rng=random.Random(seed); k=s.Kernel()
            for i in range(5):
                v=s.const('Nat.zero')
                for _ in range(rng.randrange(10)): v=s.app(s.const('Nat.succ'),v)
                k.add(f'n_{seed}_{i}',s.Decl('def',s.const('Nat'),v))
            _,raw,src,_,_=x.prepare(d.encode(k.env)); ref.compare(src,raw); Oracle().check_entries(list(k.env.items()))
    def test_budget(self): self.assertRaises(x.Abstain,x.prepare,AR,(),'shared',100)
    def test_unknown_layout(self): self.assertRaises(s.Reject,x.prepare,AR,(),'anything')
    def test_corruption(self): self.assertRaises(s.Reject,x.prepare,AR[:-1]+bytes([AR[-1]^1]))
    def test_receipt(self): self.assertEqual(json.loads(x.receipt_payload(self.receipt)),self.meta)
    def test_receipt_trailing(self): self.assertRaises(s.Reject,x.receipt_payload,self.receipt+b'x')
    def test_receipt_truncated(self): self.assertRaises(s.Reject,x.receipt_payload,self.receipt[:-1])
    def test_receipt_expansion(self): self.assertRaises(x.Abstain,x.receipt_payload,x.MAGIC+zlib.compress(b'x'*(x.MAX_BYTES+1)))
    def test_receipt_forgery(self):
        with tempfile.TemporaryDirectory() as td:
            for n,v in x.files_for(self.sel,self.src,self.receipt).items(): (Path(td)/n).write_bytes(v)
            forged=dict(self.meta,native_kernel='ACCEPT'); (Path(td)/'receipt.slt').write_bytes(x.MAGIC+zlib.compress(x.canonical(forged)))
            self.assertRaises(s.Reject,x.check_bundle,td,self.sel,self.src,self.receipt)
    def test_source_tamper(self):
        with tempfile.TemporaryDirectory() as td:
            for n,v in x.files_for(self.sel,self.src,self.receipt).items(): (Path(td)/n).write_bytes(v)
            (Path(td)/'DirectAudit.lean').write_bytes(self.src+b'\n')
            self.assertRaises(s.Reject,x.check_bundle,td,self.sel,self.src,self.receipt)
    def test_source_data_tamper(self): self.assertRaises(AssertionError,ref.compare,self.src.replace(b'.s 0,',b'.s 1,',1),AR)
    def test_source_forward_index(self): self.assertRaises(AssertionError,ref.compare,self.src.replace(b'.p 0 1',b'.p 999999 1',1),AR)
    def test_transcript_valid(self): self.assertEqual(x.audit_transcript(transcript(self.expected),b'',0,self.expected),17)
    def test_transcript_plain(self): self.assertEqual(x.audit_transcript(('\n'.join(self.expected)).encode(),b'',0,self.expected),17)
    def test_marker_only(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected[-1:]),b'',0,self.expected)
    def test_missing_control(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected[1:]),b'',0,self.expected)
    def test_missing_declaration(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected[:-2]+self.expected[-1:]),b'',0,self.expected)
    def test_duplicate_declaration(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected[:-1]+self.expected[-2:]),b'',0,self.expected)
    def test_out_of_order(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected[:3]+self.expected[3:-1][::-1]+self.expected[-1:]),b'',0,self.expected)
    def test_wrong_scope(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected[:-1]+[self.expected[-1]+'x']),b'',0,self.expected)
    def test_nonzero_with_marker(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected),b'',1,self.expected)
    def test_native_heartbeat_exhaustion(self): self.assertRaises(x.Abstain,x.audit_transcript,b'',b'error: deterministic timeout, maximum number of heartbeats exceeded',1,self.expected)
    def test_error_with_zero(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected),b'Audit.lean:1:0: error: kernel mismatch',0,self.expected)
    def test_warning_with_zero(self): self.assertRaises(s.Reject,x.audit_transcript,transcript(self.expected),b'Audit.lean:1:0: warning: declaration uses sorry',0,self.expected)
    def test_log_budget(self): self.assertRaises(x.Abstain,x.audit_transcript,b'x'*(x.MAX_LOG+1),b'',0,self.expected)
    def test_missing_native(self):
        with patch('seedlean_direct.shutil.which',return_value=None): self.assertRaises(x.Abstain,x.run_native,self.dk,self.ds,self.dsrc,'shared')
    def test_wrong_version(self):
        with patch('seedlean_direct.shutil.which',return_value='lean'),patch('seedlean_direct.process',return_value=(0,b'Lean (version 4.37.0, platform)',b'')):
            self.assertRaises(x.Abstain,x.run_native,self.dk,self.ds,self.dsrc,'shared')
    def test_native_simulated_success(self):
        with patch('seedlean_direct.shutil.which',return_value='lean'),patch('seedlean_direct.process',side_effect=[(0,b'Lean (version 4.36.0, platform)',b''),(0,transcript(self.expected),b'')]):
            v=x.run_native(self.dk,self.ds,self.dsrc,'shared'); self.assertEqual(v['audited_declarations'],17); self.assertEqual(v['native_kernel'],'ACCEPT')
    def test_native_simulated_failure(self):
        with patch('seedlean_direct.shutil.which',return_value='lean'),patch('seedlean_direct.process',side_effect=[(0,b'Lean (version 4.36.0, platform)',b''),(1,transcript(self.expected),b'error: mismatch')]):
            self.assertRaises(s.Reject,x.run_native,self.dk,self.ds,self.dsrc,'shared')
    def test_native_source_regeneration(self): self.assertRaises(s.Reject,x.run_native,self.dk,self.ds,self.dsrc+b'\n','shared')
    def test_native_scope_mismatch(self): self.assertRaises(s.Reject,x.run_native,self.dk,AR,self.dsrc,'shared')
    def test_timeout(self):
        with tempfile.TemporaryDirectory() as td,patch('seedlean_direct.subprocess.run',side_effect=subprocess.TimeoutExpired('lean',1)):
            self.assertRaises(x.Abstain,x.process,'lean',[],1,td)
    def test_utf8_pipe_error(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'invalid.sld'; p.write_bytes(b'bad')
            q=subprocess.run([sys.executable,str(HERE/'seedlean_direct.py'),'export',str(p),'-o',str(Path(td)/'out')],capture_output=True,env={**__import__('os').environ,'PYTHONIOENCODING':'cp1252'})
            self.assertEqual(q.returncode,1); self.assertIn(b'REJECT',q.stdout)
    def test_unicode_error_reporting(self):
        snippet="import seedlean_direct as x; import seedlean as s; from unittest.mock import patch; p=patch('seedlean_direct.prepare',side_effect=s.Reject('\\u2200')); p.start(); raise SystemExit(x.main(['export','demo.sld','-o','unused']))"
        q=subprocess.run([sys.executable,'-c',snippet],cwd=HERE,capture_output=True,env={**__import__('os').environ,'PYTHONIOENCODING':'cp1252'})
        self.assertEqual(q.returncode,1); self.assertIn('∀'.encode('utf8'),q.stdout); self.assertNotIn(b'UnicodeEncodeError',q.stderr)
    def test_info_only_prefix(self):
        self.assertEqual(x.audit_transcript(('\n'.join('info: '+m for m in self.expected)).encode(),b'',0,self.expected),17)
    def test_no_async_admission(self):
        self.assertIn(b'env.addDeclCore',self.src); self.assertNotIn(b'Lean.addDecl ',self.src); self.assertIn(b'debug.skipKernelTC false',self.src)
    def test_checked_index(self): self.assertIn(b'match es[i]?',self.src); self.assertNotIn(b'es[i]!',self.src)
    def test_oracle_arithmetic(self): self.assertEqual(Oracle().check_entries(list(self.k.env.items())),27235)
    def test_deterministic(self): self.assertEqual(x.prepare(DEMO)[1:],x.prepare(DEMO)[1:])

if __name__=='__main__': unittest.main()
