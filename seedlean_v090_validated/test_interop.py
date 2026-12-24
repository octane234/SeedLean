import json, unittest, tempfile, subprocess, sys, random, zlib
from pathlib import Path
from unittest.mock import patch
import seedlean as s, seedlean_dag as d, seedlean_interop as b, reference_dag as rd, reference_interop as r
HERE=Path(__file__).resolve().parent

def rows(blob): return [json.loads(x) for x in blob.splitlines()]
def blob(rs): return b'\n'.join(b.canonical(x) for x in rs)+b'\n'
def small(): return d.load(HERE/'demo.sld')
def pure():
    k=s.Kernel(); k.add('id0',s.Decl('theorem',s.pi(s.sort(0),s.pi(s.var(0),s.var(1))),s.lam(s.sort(0),s.lam(s.var(0),s.var(0))))); return k

def foreign_fixture():
    return b.Writer().emit(pure())

class BridgeTests(unittest.TestCase):
    def test_full_roundtrip(self):
        src=(HERE/'arithmetic.sld').read_bytes(); k,nd,lean,receipt=b.prepare(src)
        self.assertEqual(d.encode(b.Reader(True).parse(nd).env),src)
        self.assertEqual(len(b.fingerprints(k)),31)
        expected=dict(line.split() for line in (HERE/'arithmetic_dag_results.txt').read_text().splitlines() if len(line.split())==2 and len(line.split()[1])==64)
        self.assertEqual(b.fingerprints(k),expected)
    def test_pure_roundtrip_without_nat(self): self.assertEqual(b.Reader().parse(foreign_fixture()).env,pure().env)
    def test_nat_requires_opt_in(self):
        with self.assertRaisesRegex(s.Reject,'Nat profile'): b.Reader().parse(b.Writer().emit(d.load(HERE/'arithmetic.sld')))
    def test_oracle_arithmetic(self): self.assertGreater(r.Oracle().check_entries(rd.read_fixture((HERE/'arithmetic.sld').read_bytes())),0)
    def test_oracle_demo(self): self.assertGreater(r.Oracle().check_entries(rd.read_fixture((HERE/'demo.sld').read_bytes())),0)
    def test_oracle_extracted(self): self.assertGreater(r.Oracle().check_entries(rd.read_fixture((HERE/'add_comm.sld').read_bytes())),0)
    def test_seeded_roundtrip(self):
        for seed in range(101,110):
            rng=random.Random(seed); k=pure()
            for i in range(5):
                n=rng.randrange(10); t=s.const('Nat.zero')
                for _ in range(n): t=s.app(s.const('Nat.succ'),t)
                k.add(f'd_{seed}_{i}',s.Decl('def',s.const('Nat'),t))
            q=b.Reader(True).parse(b.Writer().emit(k)); self.assertEqual(k.env,q.env); r.Oracle().check_entries(list(q.env.items()))
    def test_all_individual_theorems(self):
        k=d.load(HERE/'arithmetic.sld')
        for n,h in b.fingerprints(k).items():
            raw,q=d.pack(k,[n]); _,nd,_,_=b.prepare(raw); z=b.Reader(True).parse(nd); self.assertEqual(b.fingerprints(z)[n],h)
    def test_native_fixture(self):
        # Manually authored version 3.1 subset, independent of Writer.
        rs=rows(foreign_fixture())
        meta=rs[0]; records=[meta,{'in':1,'str':{'pre':0,'str':'native_id'}},{'ie':0,'sort':0},{'ie':1,'bvar':0},{'ie':2,'bvar':1},{'ie':3,'forallE':{'name':0,'type':1,'body':2,'binderInfo':'default'}},{'ie':4,'forallE':{'name':0,'type':0,'body':3,'binderInfo':'default'}},{'ie':5,'lam':{'name':0,'type':1,'body':1,'binderInfo':'default'}},{'ie':6,'lam':{'name':0,'type':0,'body':5,'binderInfo':'default'}},{'thm':{'name':1,'levelParams':[],'type':4,'value':6,'all':[1]}}]
        q=b.Reader().parse(blob(records)); self.assertEqual(q.env['native_id'],pure().env['id0'])
    def test_duplicate_json(self):
        raw=foreign_fixture().replace(b'"ie":0',b'"ie":0,"ie":0',1)
        with self.assertRaisesRegex(s.Reject,'duplicate JSON'): b.Reader().parse(raw)
    def test_duplicate_index(self):
        rs=rows(foreign_fixture()); rs.insert(2,rs[1]); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_forward_index(self):
        rs=rows(foreign_fixture()); rs.insert(1,{'ie':100,'app':{'fn':999,'arg':999}}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_boolean_index(self):
        rs=rows(foreign_fixture()); rs.insert(1,{'ie':True,'sort':0}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_unsupported_records(self):
        for tag in ['axiom','opaque','quot','inductive']:
            rs=rows(foreign_fixture()); rs.append({tag:{}}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_unsupported_expr(self):
        for tag in ['letE','proj','natVal','strVal','mdata','fvar','mvar']:
            rs=rows(foreign_fixture()); rs.insert(1,{'ie':200,tag:0}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_unsupported_levels(self):
        for tag in ['max','imax','param']:
            rs=rows(foreign_fixture()); rs.insert(1,{'il':1,tag:0}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_level_param_decl(self):
        rs=rows(foreign_fixture()); rs[-1]['thm']['levelParams']=[1]; self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_implicit_binders(self):
        for ann in ['implicit','strictImplicit','instImplicit']:
            rs=rows(foreign_fixture()); next(x['lam'] for x in rs if 'lam'in x)['binderInfo']=ann; self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_wrong_version(self):
        rs=rows(foreign_fixture()); rs[0]['meta']['format']['version']='2.0.0'; self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_forged_proof(self):
        rs=rows(foreign_fixture()); rs[-1]['thm']['value']=rs[-1]['thm']['type']; self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_oracle_rejects_wrong_proof(self):
        q=pure().env['id0']; self.assertRaises(s.Reject,r.Oracle().check_entries,[('bad',s.Decl('theorem',q.typ,q.typ))])
    def test_unknown_constant(self):
        rs=rows(foreign_fixture()); rs.insert(1,{'ie':100,'const':{'name':0,'us':[]}}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_self_reference(self):
        rs=rows(foreign_fixture()); n=rs[-1]['thm']['name']; rs.insert(-1,{'ie':99,'const':{'name':n,'us':[]}}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_unsafe_partial(self):
        k=s.Kernel(); k.add('x',s.Decl('def',s.sort(1),s.sort(0)))
        for mode in ['unsafe','partial']:
            rs=rows(b.Writer().emit(k)); rs[-1]['def']['safety']=mode; self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_bomb(self):
        rs=rows(foreign_fixture()); rs.append({'ie':100,'sort':0})
        for i in range(101,125): rs.append({'ie':i,'app':{'fn':i-1,'arg':i-1}})
        self.assertRaises(b.Abstain,b.Reader().parse,blob(rs))
    def test_depth_bound(self):
        rs=rows(foreign_fixture()); rs.append({'ie':100,'sort':0})
        for i in range(101,190): rs.append({'ie':i,'app':{'fn':i-1,'arg':100}})
        self.assertRaises(b.Abstain,b.Reader().parse,blob(rs))
    def test_byte_limit(self):
        raw=foreign_fixture()
        with patch.object(b,'MAX_BYTES',10): self.assertRaises(b.Abstain,b.Reader().parse,raw)
    def test_name_injection(self):
        n='weird-name.foo'; k=s.Kernel(); k.add(n,s.Decl('def',s.sort(1),s.sort(0))); self.assertNotIn(n.encode(),b.lean_source(k)); self.assertEqual(b.Reader().parse(b.Writer().emit(k)).env,k.env)
    def test_primitive_name_collision(self): self.assertRaises(s.Reject,b.local_name,b.foreign_name('Nat'))
    def test_name_component_dot(self):
        rs=rows(foreign_fixture()); rs.insert(1,{'in':999,'str':{'pre':0,'str':'x.y'}}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_bad_hex(self): self.assertRaises(s.Reject,b.local_name,'SeedLean06.d_GG')
    def test_receipt_status_and_determinism(self):
        raw=(HERE/'demo.sld').read_bytes(); a=b.prepare(raw); c=b.prepare(raw); self.assertEqual(a[1:],c[1:]); rec=json.loads(zlib.decompress(a[-1][5:])); self.assertEqual(rec['native_kernel'],'UNVERIFIED'); self.assertEqual(rec['dag_sha256'],b.sha(raw))
    def test_lean_missing(self):
        with patch.object(b.shutil,'which',return_value=None): self.assertRaises(b.Abstain,b.run_lean,b'')
    def test_runner_no_marker(self):
        q=subprocess.CompletedProcess([],0,b'not verified',b'')
        with patch.object(b.shutil,'which',return_value='lean'),patch.object(b.subprocess,'run',return_value=q): self.assertRaises(s.Reject,b.run_lean,b'')
    def test_runner_timeout(self):
        with patch.object(b.shutil,'which',return_value='lean'),patch.object(b.subprocess,'run',side_effect=subprocess.TimeoutExpired('lean',1)): self.assertRaises(b.Abstain,b.run_lean,b'')
    def test_lean_source_explicit(self):
        src=b.lean_source(d.load(HERE/'arithmetic.sld')).decode(); self.assertIn('@Nat.rec.{2}',src); self.assertIn('slAudit',src); self.assertEqual(src.count('run_cmd slAudit'),45); self.assertNotIn('sorry',src); self.assertNotIn('@Eq ',src)
    def test_tamper_bundle(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'out'; raw=HERE/'demo.sld'; self.assertEqual(b.main(['export',str(raw),'-o',str(p)]),0); (p/'receipt.slt').write_bytes(b'forged'); self.assertEqual(b.main(['verify',str(raw),str(p)]),1)
    def test_cli_import_reject_atomic(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td)/'bad'; out=Path(td)/'out.sld'; p.write_bytes(b'{}\n'); self.assertEqual(b.main(['import',str(p),'-o',str(out)]),1); self.assertFalse(out.exists())
    def test_native_alias_collision(self):
        rs=rows(foreign_fixture()); nameid=rs[-1]['thm']['name']; old=rs[-1]['thm']; rs.append({'in':999,'str':{'pre':0,'str':'id0'}}); rs.append({'thm':dict(old,name=999,all=[999])}); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_oracle_budget(self): self.assertRaises(s.Reject,r.Oracle(1).check_entries,list(pure().env.items()))
    def test_rec_profile_level_count(self):
        for u in ([],[0,1]): self.assertRaises(s.Reject,b.bridge_const,'Nat.rec',u,{},True)
    def test_transport_receipt_binds_source(self):
        k,nd,src,rec=b.prepare((HERE/'demo.sld').read_bytes()); j=json.loads(zlib.decompress(rec[5:])); self.assertEqual(j['lean_source_sha256'],b.sha(src)); self.assertEqual(j['ndjson_sha256'],b.sha(nd))
    def test_proof_irrelevance_boundary(self):
        # Lean's proof irrelevance makes F h and F g definitionally equal.
        raw='(theorem irrel (Pi P Prop (Pi h P (Pi g P (Pi F (Pi x P Prop) (Pi k (F h) (F g)))))) (lam P Prop (lam h P (lam g P (lam F (Pi x P Prop) (lam k (F h) k))))))'
        n,dcl=s.declaration(next(s.forms([raw])))
        self.assertRaises(s.Reject,s.Kernel().add,n,dcl)
        self.assertRaises(s.Reject,r.Oracle().check_entries,[(n,dcl)])
    def test_oracle_scope(self):
        dcl=s.Decl('def',s.sort(1),s.var(-1)); self.assertRaises(s.Reject,r.Oracle().check_entries,[('bad',dcl)])
    def test_total_work_budget(self):
        raw=foreign_fixture()
        with patch.object(b,'MAX_TOTAL_STEPS',1): self.assertRaises(b.Abstain,b.Reader().parse,raw)
    def test_pure_native_eq_rejected(self):
        rs=rows(foreign_fixture()); rs.extend([{'in':999,'str':{'pre':0,'str':'Eq'}},{'ie':999,'const':{'name':999,'us':[]}}]); self.assertRaises(s.Reject,b.Reader().parse,blob(rs))
    def test_receipt_trailing(self):
        raw=b'SLT06'+zlib.compress(b'{}')+b'padding'; self.assertRaises(s.Reject,b.receipt_payload,raw)
    def test_receipt_expansion(self):
        raw=b'SLT06'+zlib.compress(b'x'*10000)
        with patch.object(b,'MAX_BYTES',100): self.assertRaises(b.Abstain,b.receipt_payload,raw)
    def test_receipt_recompression(self):
        raw=b'{}'; self.assertEqual(b.receipt_payload(b'SLT06'+zlib.compress(raw,1)),b.receipt_payload(b'SLT06'+zlib.compress(raw,9)))
if __name__=='__main__': unittest.main()
