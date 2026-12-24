import copy, hashlib, itertools, json, random, struct, tempfile, unittest, zlib
from dataclasses import replace
from pathlib import Path
import seedlean as s
import seedlean_elab as e
import seedlean_provenance as p
import seedlean_dag as d
import reference_dag as ref
HERE=Path(__file__).resolve().parent
AR=(HERE/'arithmetic.sl5').read_bytes(); DEMO=(HERE/'semantic_demo.sl5').read_bytes(); SC=(HERE/'scope_demo.sl5').read_bytes(); OLD={'candidates':['first']}; NEW={'candidates':['first','second']}
SIMPLE=b'def a : Nat := 0\ndef b : Nat := a\ndef c : Nat := b\ndef spare : Nat := 1\n'

def reference_expand(blob):
    # Separate reconstruction implementation, intentionally does not import codec internals.
    raw=zlib.decompress(blob[40:]); assert hashlib.sha256(raw).digest()==blob[8:40]
    assert len(raw)==int.from_bytes(blob[4:8],'big')
    _,h,names,blocks,rows=json.loads(raw)
    fields='profile implementation_sha256 source_sha256 scope limits kernel_profile core_sha256 dag_sha256 semantic_status external_obligations'.split(); r=dict(zip(fields,h)); r['records']=[]
    def digest(o): return hashlib.sha256(json.dumps(o,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()).hexdigest()
    r['scope_sha256']=digest(r['scope']); pre=digest([r['profile'],r['scope'],r['limits']]); lookup={}
    for name,kind,span,src,dh,ip,ew,kw,stmt,di,bi in rows:
        blockhash,events=blocks[bi]; assert digest(events)==blockhash
        row=dict(name=name,kind=kind,span_chars=span,source_slice_sha256=src,declaration_sha256=dh,implicit_prefix=ip,elaboration_work=ew,kernel_work=kw,context_prefix_sha256=pre,decisions=events,direct_dependencies={names[i]:lookup.get(names[i],'kernel-primitive:'+r['kernel_profile']) for i in di})
        if kind=='theorem': row['statement_sha256']=stmt
        lookup[name]=dh; pre=digest([pre,dh,ip]); r['records'].append(row)
    return r

def reframe(obj):
    raw=e.canonical(obj); return p.MAGIC+struct.pack('>I',len(raw))+hashlib.sha256(raw).digest()+zlib.compress(raw)

class ProvenanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ar=e.compile_source(AR); cls.demo=e.compile_source(DEMO); cls.k=p.checked_env(e.compile_source((HERE/'transport_demo.sl5').read_bytes())[1]); cls.contract=json.loads((HERE/'transport_contract.json').read_text())
    def roundtrip(self,b):
        r=b[2]; blob=p.pack_receipt(r); self.assertEqual(e.canonical(p.unpack_receipt(blob)),e.canonical(r)); self.assertEqual(e.canonical(reference_expand(blob)),e.canonical(r)); return blob
    def revised(self,old,new,scope=None,news=None,lim=None):
        session=p.Session(old,scope); b,report=session.revise(new,news,lim); fresh=e.compile_source(new,scope if news is None else news,lim or e.Limits()); self.assertEqual(b[:2],fresh[:2]); self.assertEqual(e.canonical(b[2]),e.canonical(fresh[2])); return b,report
    def test_arithmetic_roundtrip(self): self.roundtrip(self.ar)
    def test_demo_roundtrip(self): self.roundtrip(self.demo)
    def test_fingerprints(self):
        self.assertEqual(self.ar[1],(HERE/'arithmetic.sld').read_bytes()); pins=dict(x.split() for x in (HERE/'baseline_v02_arithmetic_results.txt').read_text().splitlines()[1:]); self.assertEqual({x['name']:x['statement_sha256'] for x in p.unpack_receipt(p.pack_receipt(self.ar[2]))['records'] if 'statement_sha256' in x},pins); self.assertEqual(ref.read_fixture(self.ar[1]),d.decode(self.ar[1])[0])
    def test_deterministic(self): self.assertEqual(p.pack_receipt(self.ar[2]),p.pack_receipt(copy.deepcopy(self.ar[2])))
    def test_compression(self): self.assertLess(len(p.pack_receipt(self.ar[2])),len(e.canonical(self.ar[2])))
    def test_collision(self):
        with self.assertRaises(s.Reject): p.intern([[],[1]],lambda _: 'a')
    def test_dedup(self): self.assertEqual(len(p.intern([[],[],[1]])[0]),2)
    def test_bit_corruptions(self):
        b=p.pack_receipt(self.demo[2]); rng=random.Random(101)
        for i in rng.sample(range(len(b)),32):
            m=bytearray(b); m[i]^=1
            with self.assertRaises((s.Reject,e.Abstain,ValueError)): p.unpack_receipt(bytes(m))
    def test_trailing(self):
        with self.assertRaises(s.Reject): p.unpack_receipt(p.pack_receipt(self.demo[2])+b'x')
    def test_truncated(self):
        with self.assertRaises(s.Reject): p.unpack_receipt(p.pack_receipt(self.demo[2])[:-2])
    def test_expansion_limit(self):
        with self.assertRaises(e.Abstain): p.unpack_receipt(p.pack_receipt(self.demo[2]),100)
    def test_invalid_index(self):
        o=p.compact_object(self.demo[2]); o[-1][0][-1]=-1
        with self.assertRaises(s.Reject): p.unpack_receipt(reframe(o))
    def test_forged_block(self):
        o=p.compact_object(self.demo[2]); o[3][0][1].append({'rule':'fake'})
        with self.assertRaises(s.Reject): p.unpack_receipt(reframe(o))
    def test_valid_checksum_forged_evidence(self):
        o=p.compact_object(self.demo[2]); o[-1][0][6]+=1; r=p.unpack_receipt(reframe(o))
        with self.assertRaises(s.Reject): e.verify_bundle(DEMO,None,e.Limits(),*self.demo[:2],r)
    def test_bad_parent(self):
        r=copy.deepcopy(self.demo[2]); r['records'][0]['elaboration_work']+=1
        with self.assertRaises(s.Reject): p.Session(DEMO,bundle=(*self.demo[:2],r))
    def test_noop(self): self.assertEqual(self.revised(AR,AR)[1]['reused'],45)
    def test_comments(self): self.assertEqual(self.revised(SIMPLE,b'-- comment\n'+SIMPLE)[1]['reused'],4)
    def test_unrelated_revision(self): self.assertEqual(self.revised(SIMPLE,SIMPLE.replace(b'spare : Nat := 1',b'spare : Nat := 2'))[1]['reused'],3)
    def test_transitive_revision(self):
        _,r=self.revised(SIMPLE,SIMPLE.replace(b'a : Nat := 0',b'a : Nat := 1')); self.assertEqual([x['name'] for x in r['records'] if not x['reused']],['a','b','c'])
    def test_reorder(self): self.assertEqual(self.revised(SIMPLE,SIMPLE.splitlines(keepends=True)[-1]+b''.join(SIMPLE.splitlines(keepends=True)[:-1]))[1]['reused'],4)
    def test_remove(self): self.assertEqual(self.revised(SIMPLE,b'\n'.join(SIMPLE.splitlines()[:-1]))[1]['removed'],['spare'])
    def test_remove_dependency(self):
        with self.assertRaises(s.Reject): p.Session(SIMPLE).revise(b'\n'.join(SIMPLE.splitlines()[1:]))
    def test_implicit_signature_change(self):
        a=b'def f (A : Type) (x : A) : A := x\ndef t : Nat := f Nat 0\n'; b=a.replace(b'(A : Type)',b'{A : Type}')
        with self.assertRaises(s.Reject): p.Session(a).revise(b)
    def test_scope_expansion(self):
        session=p.Session(SC,OLD)
        with self.assertRaises(e.Ambiguous): session.revise(SC,NEW)
        p.checked_env(session.blob)
    def test_scope_repair(self): self.assertEqual(self.revised(SC,SC.replace(b'by assumption',b'by exact @first'),OLD,NEW)[1]['reused'],2)
    def test_scope_obligation_only(self): self.assertEqual(self.revised(SC,SC,OLD,{'candidates':['first'],'obligations':['new meaning']})[1]['reused'],3)
    def test_late_candidate(self):
        a=b'def f {A : Type} (x : A) : A := x\ndef t : Nat := f 0\ndef N : Type := Nat\n'; self.assertEqual(self.revised(a,a,{}, {'candidates':['N']})[1]['reused'],3)
    def test_implicit_candidate_expansion(self):
        a=b'def N : Type := Nat\ndef f {A : Type} (x : A) : A := x\ndef t : Nat := f 0\n'
        with self.assertRaises(e.Ambiguous): p.Session(a).revise(a,{'candidates':['N']})
    def test_candidate_revision(self):
        a=b'def N : Type := Prop\ndef f {A : Type} (x : A) : A := x\ndef t : Nat := f 0\n'
        with self.assertRaises(e.Ambiguous): p.Session(a,{'candidates':['N']}).revise(a.replace(b':= Prop',b':= Nat'))
    def test_contract_change(self): self.assertEqual(self.revised(SIMPLE,SIMPLE,lim=replace(e.Limits(),steps=400000))[1]['reused'],0)
    def test_budget(self):
        with self.assertRaises(e.Abstain): p.Session(SIMPLE).revise(SIMPLE,lim=replace(e.Limits(),max_total_work=1))
    def test_seeded_revisions(self):
        for seed in range(101,110):
            rng=random.Random(seed); lines=[f'def a{i} : Nat := '+(str(rng.randrange(5)) if i==0 or rng.randrange(3)==0 else 'a'+str(rng.randrange(i))) for i in range(12)]
            raw=('\n'.join(lines)+'\n').encode(); session=p.Session(raw)
            for _ in range(5):
                i=rng.randrange(len(lines)); changed=list(lines); changed[i]=f'def a{i} : Nat := {rng.randrange(5)}'; new=('\n'.join(changed)+'\n').encode(); b,r=session.revise(new); fresh=e.compile_source(new); self.assertEqual(b[:2],fresh[:2]); self.assertEqual(e.canonical(b[2]),e.canonical(fresh[2]))
                # Independent transitive closure via iterative reachability on old references.
                affected={i} if changed[i]!=lines[i] else set()
                for j in range(i+1,len(lines)):
                    tail=lines[j].split(':= ')[1]
                    if tail.startswith('a') and int(tail[1:]) in affected: affected.add(j)
                self.assertEqual({int(x['name'][1:]) for x in r['records'] if not x['reused']},affected)
    def test_repair(self): self.assertEqual(p.repair(['A'],[['A','B'],['B','C'],['C','D']])['minimal_repairs'],[['B','D'],['C']])
    def test_repair_no_conflict(self): self.assertEqual(p.repair(['A'],[['A']])['minimal_repairs'],[[]])
    def test_repair_empty_edge(self): self.assertFalse(p.repair([], [[]])['feasible'])
    def test_repair_lost(self): self.assertEqual(p.repair(['A'],[['A','B']],[])['minimal_repairs'],[['A'],['B']])
    def test_repair_budget(self):
        with self.assertRaises(e.Abstain): p.repair([],[[str(i) for i in range(17)]])
    def test_seeded_repairs(self):
        for seed in range(101,110):
            rng=random.Random(seed); u=list('abcde')
            for _ in range(12):
                edges=[set(x for x in u if rng.randrange(2)) for _ in range(4)]; portfolio=set(x for x in u if rng.randrange(2)); valid=[]
                for bits in itertools.product([0,1],repeat=5):
                    a={x for x,bit in zip(u,bits) if bit};
                    if not a&portfolio and all((a|portfolio)&edge for edge in edges): valid.append(a)
                want={frozenset(a) for a in valid if not any(b<a for b in valid)}; got=p.repair(list(portfolio),list(map(list,edges))); self.assertEqual({frozenset(x) for x in got['minimal_repairs']},want)
    def test_transport(self): self.assertEqual(p.transport(self.k,self.contract)['external_intended_meaning'],'UNVERIFIED')
    def test_wrong_direction(self):
        c=dict(self.contract,forward='formal_step')
        with self.assertRaises(s.Reject): p.transport(self.k,c)
    def test_missing_bridge(self):
        c=dict(self.contract,backward='missing')
        with self.assertRaises(s.Reject): p.transport(self.k,c)
    def test_alternatives(self): self.assertEqual([x['status'] for x in p.alternatives(self.k,'formal_step',['alternate','dependent_alt','back','missing'])['alternatives']],['CHECKED','INCOMPATIBLE','DEPENDS_ON_TARGET','UNAVAILABLE'])
    def test_alternative_revision(self):
        raw=(HERE/'transport_demo.sl5').read_bytes(); new=raw.replace(b' theorem alternate (h : FH) : FC := by intro P p; exact p\n',b''); k=p.checked_env(e.compile_source(new)[1]); report=p.compare_alternatives(self.k,k,'formal_step',['alternate','back']); self.assertEqual([x['transition'] for x in report['rows']],['LOST','NOT_AVAILABLE'])
    def test_alternative_survival(self): self.assertEqual(p.compare_alternatives(self.k,self.k,'formal_step',['alternate'])['rows'][0]['transition'],'SURVIVES')
    def test_alternative_self(self):
        with self.assertRaises(s.Reject): p.alternatives(self.k,'formal_step',['formal_step'])
    def test_dictionary_amplification(self):
        from unittest.mock import patch
        raw=b''.join(f'def a{i} : Nat := 0\n'.encode() for i in range(30)); r=e.compile_source(raw)[2]
        for row in r['records']: row['decisions']=[{'rule':'fake','payload':'x'*2000}]
        blob=p.pack_receipt(r)
        with patch.object(p,'MAX_RAW',20000):
            with self.assertRaises(e.Abstain): p.unpack_receipt(blob)
    def test_transitive_candidate_revision(self):
        a=b'def X : Type := Prop\ndef N : Type := X\ndef f {A : Type} (x : A) : A := x\ndef t : Nat := f 0\n'
        with self.assertRaises(e.Ambiguous): p.Session(a,{'candidates':['N']}).revise(a.replace(b':= Prop',b':= Nat'))
    def test_evidence_address_survives_comments(self):
        _,r=self.revised(SIMPLE,b'-- comment\n'+SIMPLE)
        self.assertTrue(all(x['old_evidence_sha256']==x['new_evidence_sha256'] for x in r['records']))
    def test_evidence_address_changes_transitively(self):
        _,r=self.revised(SIMPLE,SIMPLE.replace(b'a : Nat := 0',b'a : Nat := 1'))
        self.assertEqual([x['name'] for x in r['records'] if x['old_evidence_sha256']!=x['new_evidence_sha256']],['a','b','c'])
    def test_transport_composition_independent_admission(self):
        result=p.transport(self.k,self.contract); form=f'(theorem composed {result["composed_type"]} {result["composed_proof"]})'
        name,decl=s.declaration(next(s.forms([form]))); k=s.Kernel()
        for n,dcl in self.k.env.items(): k.add(n,dcl)
        k.add(name,decl); self.assertIn(name,k.env)
    def test_alternative_body_revision(self):
        raw=(HERE/'transport_demo.sl5').read_bytes(); new=raw.replace(b'theorem alternate (h : FH) : FC := by intro P p; exact p',b'theorem alternate (h : FH) : FC := fun (P : Prop) (p : P) => (fun (q : P) => q) p')
        k=p.checked_env(e.compile_source(new)[1]); self.assertEqual(p.compare_alternatives(self.k,k,'formal_step',['alternate'])['rows'][0]['transition'],'REVALIDATED')
    def test_bundle(self):
        with tempfile.TemporaryDirectory() as td:
            out=Path(td)/'bundle'; p.write_bundle(out,self.demo); b=p.read_bundle(out); e.verify_bundle(DEMO,None,e.Limits(),*b)
            with self.assertRaises(s.Reject): p.write_bundle(out,self.demo)
if __name__=='__main__': unittest.main()
