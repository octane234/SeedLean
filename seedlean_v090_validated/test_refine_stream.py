import copy, hashlib, io, json, random, sqlite3, tempfile, unittest, zlib
from pathlib import Path
from unittest.mock import patch
import seedlean_refine_stream as x, seedlean_refine as r, seedlean as s, seedlean_dag as dag, formal_audit as fa, reference_refine_stream as ref
H=Path(__file__).resolve().parent
class StreamRefinementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.parent=(H/'arithmetic.sld').read_bytes(); cls.demo=(H/'demo.sld').read_bytes(); cls.tr=r.decode((H/'arithmetic_refinement.slr').read_bytes()); cls.one=r.decode((H/'identity_refinement.slr').read_bytes()); cls.baseline=r.verify(cls.parent,cls.tr,dual=False)
    def setUp(self): self.tmp=tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup); self.dir=Path(self.tmp.name); self.path=self.dir/'trace.srx'
    def wire(self,records):
        with self.path.open('wb') as f: x.write_records(records,f)
    def check(self,trace=None,parent=None,targets=(),**kw):
        self.wire(x.rows_for(trace or self.tr)); return x.verify(parent or self.parent,self.path,targets,**kw)
    def reject(self,records,parent=None,targets=()):
        with self.assertRaises((r.Failure,r.Abstain,s.Reject,sqlite3.Error,ValueError,TypeError,IndexError)): self.wire(records); x.verify(parent or self.parent,self.path,targets)
    def mut(self,f):
        tr=copy.deepcopy(self.tr); f(tr); self.reject(x.rows_for(tr))
    def row(self,tr,rule): return next(row for group in tr['groups'] for row in group[-1] if row[0]==rule)
    def test_exact_legacy_roundtrip(self):
        for n in ('identity','add_comm','arithmetic'):
            self.assertEqual(ref.decode((H/(n+'_refinement.srx')).read_bytes()),r.decode((H/(n+'_refinement.slr')).read_bytes()))
    def test_deterministic_pack(self):
        self.wire(x.rows_for(self.tr)); first=self.path.read_bytes(); self.wire(x.rows_for(self.tr)); self.assertEqual(self.path.read_bytes(),first); self.assertEqual(ref.decode(first),self.tr)
    def test_full(self):
        a=self.check(dual=True); self.assertEqual(a['fingerprints'],fa.frozen_fps()); self.assertEqual(a['kernel_work'],21596); self.assertEqual(a['oracle_work'],27235); self.assertEqual(a['rows'],4659); self.assertEqual(a['stream_sha256'],x.file_sha(self.path))
    def test_logical_counts(self):
        a=self.check(); self.assertEqual(a['rules'],self.baseline['rules']); self.assertEqual(a['replay_work'],self.baseline['replay_work']); self.assertEqual(a['selected_sha256'],self.baseline['selected_sha256'])
    def test_cache_zero(self):
        a=self.check(capacity=0); self.assertEqual(a['premise_cache_peak'],0); self.assertEqual(a['premise_cache']['reloads'],sum(len(row[4]) for g in self.tr['groups'] for row in g[-1])+2*len(self.tr['groups'])); self.assertEqual(a['replay_work'],self.baseline['replay_work'])
    def test_cache_capacity(self):
        for c in (1,4,16,32):
            a=self.check(capacity=c); self.assertLessEqual(a['premise_cache_peak'],c); self.assertEqual(a['fingerprints'],self.baseline['fingerprints'])
    def test_term_cache_zero(self):
        a=self.check(cache=0); self.assertEqual(a['rules'],self.baseline['rules'])
    def test_liveness_independent(self):
        a=self.check(); expected=0
        for g in self.tr['groups']:
            rows=g[-1]; ends=list(range(len(rows)))
            for i,row in enumerate(rows):
                for j in row[4]: ends[j]=i
            for j in g[4]: ends[j]=len(rows)
            expected=max(expected,max(sum(j<=i<=e for j,e in enumerate(ends)) for i in range(len(rows))))
        self.assertEqual(a['syntactic_live_peak'],expected)
    def test_sharing_is_not_admission(self):
        p=dag.encode({f'p{i}':s.Decl('theorem',('p',('s',0),('p',('v',0),('v',1))),('l',('s',0),('l',('v',0),('v',0)))) for i in range(16)})
        t=r.generate(p); a=self.check(t,p); self.assertEqual(a['unique_templates'],11); self.assertEqual(a['rows'],176); self.assertEqual(a['replay_work'],16*61)
    def test_independent_of_kernel(self):
        self.wire(x.rows_for(self.tr))
        with patch.object(s.Kernel,'infer',side_effect=AssertionError()),patch.object(s.Kernel,'equal',side_effect=AssertionError()),patch.object(s,'shift',side_effect=AssertionError()),patch.object(s,'instantiate',side_effect=AssertionError()): self.assertEqual(x.verify(self.parent,self.path)['fingerprints'],fa.frozen_fps())
    def test_exact_native_sources(self):
        for n,p,targets in [('identity',self.demo,['identity']),('add_comm',self.parent,['add_comm']),('arithmetic',self.parent,[])]:
            old,aud=r.formal_source(p,r.decode((H/(n+'_refinement.slr')).read_bytes()),targets); path=self.dir/(n+'.lean'); a=x.source(p,H/(n+'_refinement.srx'),path,targets); self.assertEqual(path.read_bytes(),old); self.assertEqual(a['audits'],aud); self.assertEqual(a['source_sha256'],r.sha(old))
    def test_source_budget_atomic(self):
        out=self.dir/'a.lean'
        with self.assertRaises(r.Abstain): x.source(self.demo,H/'identity_refinement.srx',out,['identity'],source_limit=100)
        self.assertFalse(out.exists())
    def test_no_overwrite(self):
        self.path.write_bytes(b'keep')
        with self.assertRaises(r.Failure): x.pack(self.demo,self.one,self.path,['identity'])
        self.assertEqual(self.path.read_bytes(),b'keep')
    def test_pack_bad_trace_atomic(self):
        t=copy.deepcopy(self.one); t['groups'][0][4][1]=0
        with self.assertRaises(r.Failure): x.pack(self.demo,t,self.path,['identity'])
        self.assertFalse(self.path.exists())
    def test_checksum(self):
        b=bytearray((H/'identity_refinement.srx').read_bytes()); b[-1]^=1; self.path.write_bytes(b)
        with self.assertRaises(r.Failure): x.verify(self.demo,self.path,['identity'])
    def test_truncated(self):
        self.path.write_bytes((H/'identity_refinement.srx').read_bytes()[:-5])
        with self.assertRaises(r.Failure): x.verify(self.demo,self.path,['identity'])
    def test_trailing_member(self):
        b=(H/'identity_refinement.srx').read_bytes(); self.path.write_bytes(b[:-32]+zlib.compress(b'junk')+b[-32:])
        with self.assertRaises(r.Failure): x.verify(self.demo,self.path,['identity'])
    def test_overlong_varint(self):
        b=b'\x81\x00\x06'; self.path.write_bytes(x.MAGIC+zlib.compress(b)+hashlib.sha256(b).digest())
        with self.assertRaises(r.Failure): list(x.read_records(self.path))
    def test_unknown_tag(self):
        b=b'\x01\xff'; self.path.write_bytes(x.MAGIC+zlib.compress(b)+hashlib.sha256(b).digest())
        with self.assertRaises(r.Failure): list(x.read_records(self.path))
    def test_wrong_parent(self): self.mut(lambda t:t.update(parent_sha256='0'*64))
    def test_wrong_selected(self): self.mut(lambda t:t.update(selected_sha256='0'*64))
    def test_wrong_contract(self): self.mut(lambda t:t['contract']['files'].update({'seedlean.py':'0'*64}))
    def test_wrong_root(self): self.mut(lambda t:t['groups'][-1][4].__setitem__(1,t['groups'][-1][4][0]))
    def test_missing_group(self): self.mut(lambda t:t['groups'].pop())
    def test_swapped_groups(self): self.mut(lambda t:t['groups'].__setitem__(slice(0,2),t['groups'][:2][::-1]))
    def test_future_premise(self): self.mut(lambda t:self.row(t,'var')[4].__setitem__(0,99999))
    def test_context_collision(self): self.mut(lambda t:self.row(t,'var').__setitem__(1,[]))
    def test_wrong_lift(self): self.mut(lambda t:self.row(t,'lift')[5].__setitem__(0,2))
    def test_wrong_subst(self): self.mut(lambda t:self.row(t,'subst')[5].__setitem__(2,1))
    def test_wrong_conversion(self): self.mut(lambda t:self.row(t,'coerce')[4].__setitem__(2,0))
    def test_wrong_delta(self): self.mut(lambda t:self.row(t,'delta').__setitem__(3,self.row(t,'delta')[2]))
    def test_duplicate_terms(self): self.mut(lambda t:t['terms'].append(t['terms'][0]))
    def test_forward_term(self): self.mut(lambda t:next(z for z in t['terms'] if z[0] in ('p','a','l')).__setitem__(1,len(t['terms'])))
    def test_duplicate_context(self):
        a=list(x.rows_for(self.one)); j=next(i for i,z in enumerate(a) if z[0]=='c'); a.insert(j,a[j]); self.reject(a,self.demo,['identity'])
    def test_missing_occurrence(self):
        a=list(x.rows_for(self.one)); next(z for z in a if z[0]=='p')[1].pop(); self.reject(a,self.demo,['identity'])
    def test_wrong_template(self):
        a=list(x.rows_for(self.one)); next(z for z in a if z[0]=='p')[1][0]=99999; self.reject(a,self.demo,['identity'])
    def test_work_limit(self):
        self.wire(x.rows_for(self.one))
        with self.assertRaises(r.Abstain): x.verify(self.demo,self.path,['identity'],limit=1)
    def test_disk_limit(self):
        self.wire(x.rows_for(self.tr))
        with self.assertRaises(sqlite3.OperationalError): x.verify(self.parent,self.path,disk_bytes=65536)
    def test_expansion(self):
        a=list(x.rows_for(self.one)); j=next(i for i,z in enumerate(a) if z[0]=='c'); a[1:j]=[['t',['s',0]]]+[['t',['a',i,i]] for i in range(20)]; self.reject(a,self.demo,['identity'])
    def test_missing_native(self):
        with self.assertRaises(r.Abstain): x.native(self.demo,H/'identity_refinement.srx',['identity'],exe='seedlean_absent_072')
    def simulated_log(self):
        return ('\n'.join([f"'SeedLeanFormal.{n}' depends on axioms: [propext]" for n in fa.THEOREMS]+['SEEDLEAN07_FORMAL_SPEC_COMPLETE','SEEDLEAN07_FORMAL_FIXTURES_COMPLETE']+[f"'SeedLeanFormal.Refinement071.{n}' depends on axioms: [propext, Quot.sound]" for n in ('admitted0','complete')]+[r.MARKER])+'\n').encode()
    def test_native_success_simulated(self):
        ver=b'Lean (version 4.36.0, mock)'; log=self.simulated_log()
        with patch.object(x.shutil,'which',return_value='mock'), patch.object(x.direct,'process',side_effect=[(0,ver,b''),(0,log,b'')]):
            result=x.native(self.demo,H/'identity_refinement.srx',['identity']); self.assertEqual(result['native_formal_replay'],'ACCEPT'); self.assertEqual(len(result['axioms']),29); self.assertEqual(result['stream_sha256'],x.file_sha(H/'identity_refinement.srx'))
    def test_native_forged_marker_simulated(self):
        with patch.object(x.shutil,'which',return_value='mock'), patch.object(x.direct,'process',side_effect=[(0,b'Lean (version 4.36.0, mock)',b''),(0,r.MARKER.encode(),b'')]):
            with self.assertRaises(r.Failure): x.native(self.demo,H/'identity_refinement.srx',['identity'])
    def test_native_nonzero_simulated(self):
        with patch.object(x.shutil,'which',return_value='mock'), patch.object(x.direct,'process',side_effect=[(0,b'Lean (version 4.36.0, mock)',b''),(1,self.simulated_log(),b'')]):
            with self.assertRaises(r.Failure): x.native(self.demo,H/'identity_refinement.srx',['identity'])
    def test_native_version_simulated(self):
        with patch.object(x.shutil,'which',return_value='mock'), patch.object(x.direct,'process',return_value=(0,b'Lean (version 4.35.0, mock)',b'')):
            with self.assertRaises(r.Abstain): x.native(self.demo,H/'identity_refinement.srx',['identity'])
    def test_native_sorry_simulated(self):
        with patch.object(x.shutil,'which',return_value='mock'), patch.object(x.direct,'process',side_effect=[(0,b'Lean (version 4.36.0, mock)',b''),(0,self.simulated_log().replace(b'propext',b'sorryAx'),b'')]):
            with self.assertRaises(r.Failure): x.native(self.demo,H/'identity_refinement.srx',['identity'])
    def test_seeded_tampering(self):
        for seed in range(101,110):
            rng=random.Random(seed)
            for _ in range(4):
                tr=copy.deepcopy(self.one); row=rng.choice(tr['groups'][0][-1]); row[2]=len(tr['terms'])+rng.randrange(8); self.reject(x.rows_for(tr),self.demo,['identity'])
    def test_all_theorem_closures(self):
        for n,d in r.selected(self.parent,()):
            if d.kind=='theorem':
                a=self.check(r.generate(self.parent,[n]),self.parent,[n]); self.assertEqual(a['fingerprints'][n],fa.frozen_fps()[n])
    def test_prefix_local_collision(self):
        # A valid const row in a later prefix is forged into the first declaration.
        t=copy.deepcopy(self.tr); row=next(z for g in t['groups'][1:] for z in g[-1] if z[0]=='const' and t['terms'][z[2]][1]=='False'); t['groups'][0][-1][0]=row; self.reject(x.rows_for(t))
if __name__=='__main__': unittest.main()
