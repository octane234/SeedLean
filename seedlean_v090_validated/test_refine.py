import copy, hashlib, json, random, unittest, zlib
from pathlib import Path
import seedlean_refine as r, seedlean as s, seedlean_dag as dag, reference_dag as rd, formal_model as m, formal_audit as fa
H=Path(__file__).resolve().parent
class RefinementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parent=(H/'arithmetic.sld').read_bytes(); cls.demo=(H/'demo.sld').read_bytes(); cls.tr=r.generate(cls.parent); cls.one=r.generate(cls.parent,['add_comm']); cls.ident=r.generate(cls.demo,['identity'])
    def reject(self,tr,p=None,targets=()):
        with self.assertRaises((r.Failure,r.Abstain,s.Reject,m.ModelError)): r.verify(p or self.parent,r.decode(r.encode(tr)),targets)
    def mut(self,fn):
        a=copy.deepcopy(self.tr); fn(a); self.reject(a)
    def row(self,a,rule):
        return next(x for g in a['groups'] for x in g[-1] if x[0]==rule)
    def test_full(self):
        x=r.verify(self.parent,self.tr); self.assertEqual(x['fingerprints'],fa.frozen_fps()); self.assertEqual(x['declarations'],45); self.assertEqual(x['theorems'],31); self.assertEqual(x['kernel_work'],21596); self.assertEqual(x['oracle_work'],27235)
    def test_replay_only(self):
        x=r.verify(self.parent,self.tr,dual=False); self.assertEqual(x['fingerprints'],fa.frozen_fps()); self.assertIsNone(x['kernel_work']); self.assertFalse(x['dual_check'])
    def test_replay_independent_of_kernel_operations(self):
        from unittest.mock import patch
        with patch.object(s.Kernel,'infer',side_effect=AssertionError('kernel inference called')), patch.object(s.Kernel,'equal',side_effect=AssertionError('kernel conversion called')), patch.object(s,'shift',side_effect=AssertionError('kernel lifting called')), patch.object(s,'instantiate',side_effect=AssertionError('kernel substitution called')):
            self.assertEqual(r.verify(self.parent,self.tr,dual=False)['local_derivation_replay'],'ACCEPT')
    def test_forward_delta(self):
        p=r.Pool(); a=p.term(('c','future')); b=p.term(('c','Nat.zero')); rep=r.Replay(r.Terms(p.rows),{})
        with self.assertRaises(r.Failure): rep.record(['delta',[],a,b,[],[]])
    def test_forged_scope_erasure_replay(self):
        p=r.Pool(); nat=p.term(('c','Nat')); zero=p.term(('c','Nat.zero')); bad=p.term(('a',('l',('c','Nat'),('c','Nat.zero')),('v',0)))
        rep=r.Replay(r.Terms(p.rows),{})
        rep.record(['const',[],zero,nat,[],[]]); rep.record(['refl',[],nat,nat,[],[]])
        with self.assertRaisesRegex(r.Failure,'typing scope'): rep.record(['coerce',[],bad,nat,[0,1,0],[]])
    def test_comparison(self):
        x=r.compare_operations(self.parent,self.tr); self.assertEqual(sum(x['counts'].values()),sum(len(g[-1]) for g in self.tr['groups']))
    def test_all_theorem_closures(self):
        for n,d in rd.read_fixture(self.parent):
            if d.kind!='theorem': continue
            t=r.generate(self.parent,[n]); v=r.verify(self.parent,t,[n]); self.assertEqual(v['fingerprints'][n],fa.frozen_fps()[n]); self.assertEqual(v['declarations'],len(s.closure(dag.admit(dag.decode(self.parent)[0]),[n])))
    def test_add_comm(self):
        v=r.verify(self.parent,self.one,['add_comm']); self.assertEqual(v['declarations'],9); self.assertEqual(v['theorems'],7); self.assertEqual(v['fingerprints']['add_comm'],fa.frozen_fps()['add_comm'])
    def test_identity(self): self.assertEqual(r.verify(self.demo,self.ident,['identity'])['declarations'],1)
    def test_wire_roundtrip(self): self.assertEqual(r.decode(r.encode(self.tr)),self.tr)
    def test_deterministic(self): self.assertEqual(r.encode(r.generate(self.parent)),r.encode(self.tr))
    def test_pruning(self):
        t=r.generate(self.parent,prune=False); self.assertEqual(r.compact(t),self.tr); self.assertGreater(len(r.encode(t)),len(r.encode(self.tr))); self.assertEqual(r.verify(self.parent,t)['fingerprints'],fa.frozen_fps())
    def test_reachability(self):
        for g in self.tr['groups']:
            seen=set(); todo=g[4][:]
            while todo:
                i=todo.pop()
                if i not in seen: seen.add(i); todo.extend(g[-1][i][4])
            self.assertEqual(seen,set(range(len(g[-1]))))
    def test_checksum(self):
        b=bytearray(r.encode(self.tr)); b[12]^=1
        with self.assertRaises(r.Failure): r.decode(bytes(b))
    def test_trailing_zlib(self):
        b=r.encode(self.tr)[:-32]+zlib.compress(b'junk'); b+=hashlib.sha256(b).digest()
        with self.assertRaises(r.Failure): r.decode(b)
    def test_duplicate_json(self):
        b=r.MAGIC+zlib.compress(b'{"x":1,"x":2}'); b+=hashlib.sha256(b).digest()
        with self.assertRaises(r.Failure): r.decode(b)
    def test_noncanonical_json(self):
        b=r.MAGIC+zlib.compress(b'{ "x": 1 }'); b+=hashlib.sha256(b).digest()
        with self.assertRaises(r.Failure): r.decode(b)
    def test_truncated(self):
        b=r.encode(self.tr)[:-40]; b+=hashlib.sha256(b).digest()
        with self.assertRaises(r.Failure): r.decode(b)
    def test_contract_binding(self): self.mut(lambda a:a['contract']['files'].update({'seedlean.py':'0'*64}))
    def test_parent_binding(self): self.mut(lambda a:a.update(parent_sha256='0'*64))
    def test_selected_binding(self): self.mut(lambda a:a.update(selected_sha256='0'*64))
    def test_scope_binding(self): self.reject(self.one)
    def test_version(self): self.mut(lambda a:a.update(version='0.7.0'))
    def test_unknown_field(self): self.mut(lambda a:a.update(trusted=True))
    def test_missing_group(self): self.mut(lambda a:a['groups'].pop())
    def test_swapped_group(self): self.mut(lambda a:a['groups'].__setitem__(slice(0,2),a['groups'][:2][::-1]))
    def test_wrong_kind(self): self.mut(lambda a:a['groups'][0].__setitem__(1,'theorem'))
    def test_wrong_value_binding(self): self.mut(lambda a:a['groups'][0].__setitem__(3,a['groups'][0][2]))
    def test_wrong_root(self): self.mut(lambda a:a['groups'][-1][4].__setitem__(1,a['groups'][-1][4][0]))
    def test_unknown_rule(self): self.mut(lambda a:self.row(a,'sort').__setitem__(0,'magic'))
    def test_future_premise(self): self.mut(lambda a:self.row(a,'var')[4].__setitem__(0,999999))
    def test_context_mismatch(self): self.mut(lambda a:self.row(a,'var').__setitem__(1,[]))
    def test_wrong_lift(self): self.mut(lambda a:self.row(a,'lift')[5].__setitem__(0,2))
    def test_wrong_subst_depth(self): self.mut(lambda a:self.row(a,'subst')[5].__setitem__(2,1))
    def test_wrong_subst_arg(self): self.mut(lambda a:self.row(a,'subst')[5].__setitem__(0,999999))
    def test_wrong_beta_premise(self): self.mut(lambda a:self.row(a,'beta')[4].__setitem__(0,0))
    def test_wrong_delta_result(self): self.mut(lambda a:self.row(a,'delta').__setitem__(3,self.row(a,'delta')[2]))
    def test_wrong_cong_premise(self): self.mut(lambda a:self.row(a,'cong')[4].__setitem__(0,0))
    def test_wrong_iota_rule(self): self.mut(lambda a:self.row(a,'iota0').__setitem__(0,'iotaS'))
    def test_wrong_conversion_formation(self): self.mut(lambda a:self.row(a,'coerce')[4].__setitem__(2,0))
    def test_term_forward(self): self.mut(lambda a:next(x for x in a['terms'] if x[0] in ('p','a','l')).__setitem__(1,len(a['terms'])))
    def test_term_duplicate(self): self.mut(lambda a:a['terms'].append(a['terms'][0][:]))
    def test_bool_index(self): self.mut(lambda a:self.row(a,'sort').__setitem__(2,True))
    def test_expansion_limit(self):
        rows=[['s',0]]+[['a',i,i] for i in range(20)]
        with self.assertRaises(r.Abstain): r.Terms(rows)
    def test_replay_budget(self):
        with self.assertRaises(r.Abstain): r.verify(self.parent,self.tr,limit=1)
    def test_generation_budget(self):
        with self.assertRaises((r.Abstain,s.Reject)): r.generate(self.parent,limit=1)
    def test_missing_dependency(self):
        with self.assertRaises(r.Failure): r.generate(self.parent,['missing'])
    def test_invalid_certificate(self):
        p=dag.encode({'bad':s.Decl('def',('c','Nat'),('s',0))})
        with self.assertRaises(s.Reject): r.generate(p)
    def test_untyped_conversion_not_admission(self):
        p=dag.encode({'bad':s.Decl('def',('c','Nat'),('a',('l',('c','Nat'),('c','Nat.zero')),('v',0)))})
        with self.assertRaises(s.Reject): r.generate(p)
    def test_seeded_simple(self):
        for seed,j,a,t,wrong in m.simple_vectors():
            term=m.embed_term(t); typ=m.embed_ty(a); p=dag.encode({'probe':s.Decl('def',typ,term)}); x=r.generate(p); self.assertEqual(r.verify(p,x)['declarations'],1); self.assertEqual(r.compare_operations(p,x)['finite_operation_correspondence'],'ACCEPT')
    def test_seeded_mutations(self):
        for seed in range(101,110):
            rng=random.Random(seed)
            for _ in range(4):
                a=copy.deepcopy(self.tr); g=rng.choice(a['groups']); row=rng.choice(g[-1]); row[2]=len(a['terms'])+rng.randrange(10); self.reject(a)
    def test_native_source(self):
        src,n=r.formal_source(self.parent,self.one,['add_comm']); self.assertTrue(src.startswith((H/'SeedLean07_FormalAudit_v2.lean').read_bytes())); self.assertEqual(len(n),10); self.assertIn(b'CheckedEnv re9',src); self.assertIn(b'Eq.mp (congrArg',src); self.assertIn(b'Conv.iotaSucc',src); self.assertIn(b'SEEDLEAN071_REFINEMENT_COMPLETE',src)
    def test_baseline_audits(self):
        src=(H/'SeedLean07_FormalAudit_v2.lean').read_text(encoding='utf8'); self.assertEqual([x.split('.')[-1] for x in src.splitlines() if x.startswith('#print axioms SeedLeanFormal.')],list(fa.THEOREMS)); self.assertEqual(sum(x.startswith('example :') for x in src.splitlines()),233)
    def log(self,audits):
        return ('\n'.join([f"'SeedLeanFormal.{n}' depends on axioms: [propext]" for n in fa.THEOREMS]+['SEEDLEAN07_FORMAL_SPEC_COMPLETE','SEEDLEAN07_FORMAL_FIXTURES_COMPLETE']+[f"'SeedLeanFormal.Refinement071.{n}' does not depend on any axioms" for n in audits]+[r.MARKER])+'\n').encode()
    def test_native_log_positive(self): self.assertEqual(len(r.native_log(0,self.log(['complete']),b'', ['complete'])),28)
    def test_native_log_missing(self):
        with self.assertRaises(r.Failure): r.native_log(0,r.MARKER.encode(),b'', ['complete'])
    def test_native_log_error(self):
        with self.assertRaises(r.Failure): r.native_log(0,self.log(['complete']),b'error: broken', ['complete'])
    def test_native_log_nonzero(self):
        with self.assertRaises(r.Failure): r.native_log(1,self.log(['complete']),b'', ['complete'])
    def test_native_log_axiom(self):
        with self.assertRaises(r.Failure): r.native_log(0,self.log(['complete']).replace(b'[propext]',b'[sorryAx]'),b'', ['complete'])
    def test_native_log_duplicate(self):
        with self.assertRaises(r.Failure): r.native_log(0,self.log(['complete'])+r.MARKER.encode(),b'', ['complete'])
    def test_native_log_exhaustion(self):
        with self.assertRaises(r.Abstain): r.native_log(1,b'',b'error: maximum heartbeat count', ['complete'])
    def test_native_missing_executable(self):
        with self.assertRaises(r.Abstain): r.native(self.demo,self.ident,['identity'],exe='seedlean_nonexistent_lean_071')
if __name__=='__main__': unittest.main()
