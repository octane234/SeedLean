import copy
import io
import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import seedlean as s
import seedlean_dag as dag
import seedlean_refine as r
import seedlean_refine_stream as stream
import seedlean_dependent as d
import dependent_fixtures as f
import dependent_audit as a
import formal_audit as fa
import formal_model as model

H=Path(__file__).resolve().parent
DEMO=(H/'demo.sld').read_bytes()
ARITH=(H/'arithmetic.sld').read_bytes()
IDENTITY=H/'identity_refinement.srx'
ARITH_TRACE=H/'arithmetic_refinement.srx'
N,Z,S=d.N,d.Z,d.S

def log_records():
    return [n if n.startswith('SEEDLEAN') else f"'{n}' depends on axioms: [propext, Quot.sound]" for n in a.audit_names()]

def log(lines=None):
    return ('\n'.join(log_records() if lines is None else lines)+'\n').encode()

class Dependent080Tests(unittest.TestCase):
    def test_all_fixtures_dual(self):
        result=a.exact_controls()
        self.assertEqual(result['inference_fixtures'],95)
        self.assertEqual(result['admission_fixtures'],10)
        self.assertEqual(result['closed_positive_dual'],86)
    def test_exact_identity(self):
        result=d.exact_verify(DEMO,['identity'])
        self.assertEqual(result['fingerprints'],{'identity':fa.frozen_fps()['identity']})
        self.assertEqual(result['formal_exact_checker'],'UNVERIFIED')
    def test_exact_id(self):
        self.assertEqual(d.exact_verify(ARITH,['id'])['declarations'],1)
    def test_conversion_abstains(self):
        self.assertIsNone(d.exact_type({},(),f.NEEDS_CONVERSION))
        k=s.Kernel()
        k.add('accepted',s.Decl('def',N,f.NEEDS_CONVERSION))
        self.assertIn('accepted',k.env)
    def test_full_library_exact_abstains(self):
        with self.assertRaises(r.Abstain): d.exact_verify(ARITH)
    def test_open_context_boundary(self):
        self.assertEqual(d.exact_type({},(Z,),('v',0)),Z)
        with self.assertRaises(r.Failure): d.exact_type({},(),('v',0))
    def test_tail_relative_scope(self):
        self.assertTrue(d.context_scoped((('v',0),('s',1)),d.Work()))
        self.assertFalse(d.context_scoped((('s',1),('v',0)),d.Work()))
        with self.assertRaises(r.Failure): d.exact_type({},(('s',1),('v',0)),('v',0))
    def test_context_collision(self):
        self.assertEqual(d.exact_type({},(N,),('v',0)),N)
        self.assertEqual(d.exact_type({},(('s',1),),('v',0)),('s',1))
    def test_dependent_context_lift(self):
        self.assertEqual(d.exact_type({},(('v',0),('s',1)),('v',0)),('v',1))
    def test_dependent_application(self):
        t=('a',f.POLY,N)
        self.assertEqual(d.exact_type({},(),t),('p',N,N))
        self.assertEqual(d.exact_type({},(('s',1),),('a',f.POLY,('v',0))),('p',('v',0),('v',1)))
    def test_prefix_no_cross_context_cache(self):
        term=('c','base')
        env={'base':s.Decl('def',N,Z)}
        self.assertIsNone(d.exact_type({},(),term))
        self.assertEqual(d.exact_type(env,(),term),N)
        self.assertIsNone(d.exact_type({},(),term))
    def test_prefix_extension_preserves_type(self):
        env={'base':s.Decl('def',N,Z)}
        t=('c','base'); before=d.exact_type(env,(),t)
        env['extension']=s.Decl('def',N,('c','base'))
        self.assertEqual(d.exact_type(env,(),t),before)
    def test_duplicate_prefix_rejects(self):
        env={'base':s.Decl('def',N,Z)}
        with self.assertRaises(r.Failure): d.exact_declaration(env,'base',s.Decl('def',N,Z),101,d.Work())
        self.assertEqual(env,{'base':s.Decl('def',N,Z)})
    def test_primitive_name_rejects(self):
        with self.assertRaises(r.Failure): d.exact_declaration({},'Nat',s.Decl('def',N,Z),101,d.Work())
    def test_wrong_theorem(self):
        self.assertFalse(d.exact_declaration({},'bad',s.Decl('theorem',N,Z),101,d.Work()))
    def test_wrong_type(self):
        self.assertFalse(d.exact_declaration({},'bad',s.Decl('def',N,('s',1)),101,d.Work()))
    def test_work_limit(self):
        with self.assertRaises(r.Abstain): d.exact_verify(DEMO,['identity'],limit=1)
    def test_fuel_limit(self):
        with self.assertRaises(r.Abstain): d.exact_verify(DEMO,['identity'],fuel=0)
    def test_expansion_limit(self):
        t=Z
        for _ in range(25): t=('a',t,t)
        with self.assertRaises(r.Abstain): d.scoped(t,0,d.Work(1000))
    def test_depth_limit(self):
        t=Z
        for _ in range(r.MAX_DEPTH+1): t=('a',S,t)
        with self.assertRaises(r.Abstain): d.scoped(t,0,d.Work())
    def test_invalid_term_tags_and_bool(self):
        for t in [('w',0),('s',True),('a',Z),('c',5),['s',0]]:
            with self.subTest(t=t),self.assertRaises(r.Failure): d.exact_type({},(),t)
    def test_seeded_independent_ops(self):
        for seed,j,n,depth,amt,c,body,arg in model.vectors(12):
            got=d.lift(body,amt,c,d.Work())
            self.assertEqual(got,model.named_lift(body,n+depth+1,amt,c))
            self.assertEqual(d.subst(body,arg,depth,d.Work()),model.named_subst(body,arg,n,depth))
    def test_exact_transaction_abstains(self):
        parent=dag.encode({'first':s.Decl('def',N,Z),'second':s.Decl('def',N,f.NEEDS_CONVERSION)})
        with self.assertRaises(r.Abstain): d.exact_verify(parent)
    def test_full_audit_fingerprints(self):
        out=d.verify(ARITH,ARITH_TRACE)
        self.assertEqual(out['refinement']['fingerprints'],fa.frozen_fps())
        self.assertEqual(out['counts']['typing_judgments'],1638)
        self.assertEqual(out['counts']['application_substitution'],579)
        self.assertEqual(out['counts']['variable_lift'],256)
        self.assertEqual(out['counts']['closed_declarations'],45)
    def test_target_audit(self):
        out=d.verify(ARITH,H/'add_comm_refinement.srx',['add_comm'])
        self.assertEqual(out['refinement']['declarations'],9)
        self.assertEqual(out['refinement']['fingerprints']['add_comm'],fa.frozen_fps()['add_comm'])
    def test_zero_caches(self):
        a1=d.verify(DEMO,IDENTITY,['identity'],capacity=0,cache=0)
        a2=d.verify(DEMO,IDENTITY,['identity'])
        self.assertEqual(a1['counts'],a2['counts'])
        self.assertEqual(a1['refinement']['fingerprints'],a2['refinement']['fingerprints'])
    def test_wrong_target(self):
        with self.assertRaises(r.Failure): d.verify(DEMO,IDENTITY,['id'])
    def test_audit_budget(self):
        with self.assertRaises(r.Abstain): d.verify(ARITH,ARITH_TRACE,audit_limit=1)
    def test_replay_budget(self):
        with self.assertRaises(r.Abstain): d.verify(DEMO,IDENTITY,['identity'],limit=1)
    def test_scope_audit_failure_cleanup(self):
        def fds():
            if not Path('/proc/self/fd').exists(): return set()
            names=set()
            for p in Path('/proc/self/fd').iterdir():
                try: name=os.readlink(p)
                except FileNotFoundError: continue
                if 'seedlean080_' in name: names.add((p.name,name))
            return names
        before=fds()
        try: d.verify(ARITH,ARITH_TRACE,audit_limit=40)
        except r.Abstain as ex:
            self.assertIsNotNone(ex.__traceback__)
            self.assertEqual(fds()-before,set())
        else: self.fail('expected exhaustion')
    def test_independent_substitution_detects_fault(self):
        with patch.object(d,'subst',return_value=Z):
            with self.assertRaises(r.Failure): d.verify(ARITH,ARITH_TRACE)
    def test_independent_lift_detects_fault(self):
        with patch.object(d,'lift',return_value=Z):
            with self.assertRaises(r.Failure): d.verify(DEMO,IDENTITY,['identity'])
    def test_checksum_failure(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'bad.srx'; b=bytearray(IDENTITY.read_bytes()); b[-1]^=1; p.write_bytes(b)
            with self.assertRaises(r.Failure): d.verify(DEMO,p,['identity'])
    def test_binding_forgery(self):
        tr=r.decode((H/'identity_refinement.slr').read_bytes())
        tr['groups'][0][4][1]=tr['groups'][0][4][0]
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'bad.srx'
            with p.open('wb') as o: stream.write_records(stream.rows_for(tr),o)
            with self.assertRaises(r.Failure): d.verify(DEMO,p,['identity'])
    def test_historical_receipts(self):
        out=a.baseline_evidence()
        self.assertTrue(all(x['deterministic_fields_matched']==31 for x in out['receipts']))
        self.assertEqual([x['audits'] for x in out['receipts']],[29,37,73])
    def test_historical_tamper(self):
        with patch.object(a.r,'read',return_value=b'bad'):
            with self.assertRaises(r.Failure): a.baseline_evidence()
    def test_source_deterministic_baseline(self):
        src=a.source_bytes()
        self.assertTrue(src.startswith((H/a.BASE).read_bytes()))
        self.assertEqual(src,a.source_bytes())
        self.assertEqual(src.count(b'#print axioms SeedLeanFormal.Dependent080.'),len(a.THEOREMS))
        self.assertEqual(a.fixture_source().count(b'example : '),105)
    def test_log_success_simulated(self):
        self.assertEqual(len(a.validate_native(0,log(),b'')),51)
    def test_log_forged_marker(self):
        with self.assertRaises(r.Failure): a.validate_native(0,a.FIXTURE_MARKER.encode(),b'')
    def test_log_missing_axiom(self):
        with self.assertRaises(r.Failure): a.validate_native(0,log(log_records()[:-3]+log_records()[-2:]),b'')
    def test_log_duplicate(self):
        lines=log_records(); lines.insert(2,lines[1])
        with self.assertRaises(r.Failure): a.validate_native(0,log(lines),b'')
    def test_log_order(self):
        lines=log_records(); lines[0],lines[1]=lines[1],lines[0]
        with self.assertRaises(r.Failure): a.validate_native(0,log(lines),b'')
    def test_log_unauthorized_axiom(self):
        with self.assertRaises(r.Failure): a.validate_native(0,log().replace(b'propext',b'customAxiom',1),b'')
    def test_log_sorry(self):
        with self.assertRaises(r.Failure): a.validate_native(0,log().replace(b'propext',b'sorryAx',1),b'')
    def test_log_warning(self):
        with self.assertRaises(r.Failure): a.validate_native(0,log(),b'warning: invalid')
    def test_log_nonzero(self):
        with self.assertRaises(r.Failure): a.validate_native(1,log(),b'')
    def test_log_resource_exhaustion(self):
        with self.assertRaises(r.Abstain): a.validate_native(1,b'heartbeat limit',b'')
    def test_native_missing(self):
        with self.assertRaises(r.Abstain): a.native(exe='seedlean080_missing_lean',timeout=10)
    def test_native_version(self):
        with patch.object(a.shutil,'which',return_value='mock'),patch.object(a.direct,'process',return_value=(0,b'Lean (version 4.37.1, mock)',b'')):
            with self.assertRaises(r.Abstain): a.native(timeout=10)
    def test_native_success_simulated(self):
        with patch.object(a.shutil,'which',return_value='mock'),patch.object(a.direct,'process',side_effect=[(0,b'Lean (version 4.36.0, mock)',b''),(0,log(),b'')]):
            out=a.native(timeout=10)
        self.assertEqual(out['dependent_specification'],'ACCEPT')
        self.assertEqual(out['python_implementation_soundness'],'UNPROVEN')
        self.assertEqual(len(out['axioms']),51)
    def test_native_failure_no_receipt(self):
        with tempfile.TemporaryDirectory() as td,patch.object(a.shutil,'which',return_value='mock'),patch.object(a.direct,'process',side_effect=[(0,b'Lean (version 4.36.0, mock)',b''),(0,b'forged',b'')]):
            path=Path(td)/'receipt.json'
            self.assertEqual(a.main(['native','--receipt',str(path),'--timeout','10']),1)
            self.assertFalse(path.exists())

if __name__=='__main__': unittest.main()
