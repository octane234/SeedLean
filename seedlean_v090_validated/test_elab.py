import unittest, tempfile, subprocess, sys, json, random, copy, itertools
from pathlib import Path
from dataclasses import replace
import seedlean as s
import seedlean_dag as d
import seedlean_elab as e
import reference_dag as ref
HERE=Path(__file__).resolve().parent
ID='def sid {A : Type} (x : A) : A := x\n'
SCOPE_SRC=b'theorem first (P : Prop) (h : P) : P := h\ntheorem second (P : Prop) (h : P) : P := h\ntheorem chosen : forall (P : Prop), P -> P := by assumption\n'
class ElabTests(unittest.TestCase):
    def comp(self,text,scope=None,lim=e.Limits()): return e.compile_source(text.encode() if isinstance(text,str) else text,scope,lim)
    def bad(self,text,scope=None):
        with self.assertRaises(s.Reject): self.comp(text,scope)
    def env(self,text,scope=None): return d.admit(d.decode(self.comp(text,scope)[1])[0]).env
    def test_frozen_library(self):
        k=s.load(HERE/'arithmetic.sl'); core,blob,r=self.comp(e.render(k.env)); self.assertEqual(blob,(HERE/'arithmetic.sld').read_bytes()); pins=dict(x.split() for x in (HERE/'baseline_v02_arithmetic_results.txt').read_text().splitlines()[1:]); self.assertEqual({x['name']:x['statement_sha256'] for x in r['records'] if 'statement_sha256' in x},pins)
        self.assertEqual(ref.read_fixture(blob),list(k.env.items()))
    def test_core_independent_parser(self):
        core,blob,_=self.comp((HERE/'semantic_demo.sl5').read_bytes()); self.assertEqual([s.declaration(x) for x in s.forms(core.decode().splitlines())],d.decode(blob)[0]); self.assertEqual(ref.read_fixture(blob),d.decode(blob)[0])
    def test_identity(self): self.assertEqual(self.env('theorem t (P : Prop) (h : P) : P := h')['t'].value,s.lam(s.sort(0),s.lam(s.var(0),s.var(0))))
    def test_intro_exact(self): self.assertEqual(self.env('theorem t : forall (P : Prop), P -> P := by intro P h; exact h')['t'],self.env('theorem t (P : Prop) (h : P) : P := h')['t'])
    def test_assumption(self): self.env('theorem t (P : Prop) (h : P) : P := by assumption')
    def test_ambiguous_assumption(self): self.bad('theorem t (P : Prop) (h : P) (g : P) : P := by assumption')
    def test_explicit_repair(self): self.env('theorem t (P : Prop) (h : P) (g : P) : P := by exact h')
    def test_implicit(self): self.assertEqual(self.env(ID+'def t : Nat := sid 2')['t'],self.env(ID+'def t : Nat := @sid Nat 2')['t'])
    def test_implicit_local(self): self.env(ID+'def t (n : Nat) : Nat := sid n')
    def test_expected_type_only(self): self.env(ID+'def t : Nat -> Nat := sid')
    def test_unconstrained(self): self.bad('def f {A : Type} (n : Nat) : Nat := n\ndef t : Nat := f 0')
    def test_unconstrained_explicit(self): self.env('def f {A : Type} (n : Nat) : Nat := n\ndef t : Nat := @f Nat 0')
    def test_ambiguous_implicit_alias(self):
        self.bad('def N : Type := Nat\n'+ID+'def t : Nat := sid 0',{'candidates':['N']})
    def test_wrong_implicit_type(self): self.bad(ID+'def t : Prop := sid 2')
    def test_nested_scope(self): self.env('theorem t (P : Prop) (h : P) : P := (fun (h : P) => h) h')
    def test_arrow_capture(self): self.env('theorem t (P : Prop) : P -> P := fun (h : P) => h')
    def test_lambda_bad_domain(self): self.bad('def t : Nat -> Nat := fun (x : Prop) => 0')
    def test_universe(self): self.bad('def bad : Type := Type')
    def test_false_proof(self): self.bad('theorem bad (P : Prop) : P := P')
    def test_axiom(self): self.bad('axiom bad : Prop')
    def test_sorry(self): self.bad('theorem t (P : Prop) : P := by sorry')
    def test_self(self): self.bad('def t : Nat := t')
    def test_forward(self): self.bad('def t : Nat := u\ndef u : Nat := 0')
    def test_reserved(self): self.bad('def Nat : Type := Nat')
    def test_duplicate(self): self.bad('def t : Nat := 0\ndef t : Nat := 1')
    def test_implicit_order(self): self.bad('def t (n : Nat) {A : Type} : Nat := n')
    def test_intro_nonfunction(self): self.bad('theorem t (P : Prop) : P := by intro h; exact h')
    def test_trailing_tactics(self): self.bad('theorem t (P : Prop) (h : P) : P := by exact h; assumption')
    def test_unfinished(self): self.bad('theorem t : forall (P : Prop), P -> P := by intro P')
    def test_bad_rfl(self): self.bad((HERE/'semantic_demo.sl5').read_text()+'theorem bad : Eq Nat 0 1 := by rfl')
    def test_rfl(self): self.env((HERE/'semantic_demo.sl5').read_text())
    def test_unicode(self): self.env('theorem t : ∀ (P : Prop), P → P := λ (P : Prop) (h : P) => h')
    def test_unsupported_char(self): self.bad('def t : Nat := 0 + 1')
    def test_scope_unknown(self): self.bad('def t : Nat := 0',{'candidates':['missing']})
    def test_scope_expansion(self):
        old={'candidates':['first']}; new={'candidates':['first','second']}; core,blob,r=self.comp(SCOPE_SRC,old)
        with self.assertRaises(e.Stale): e.verify_bundle(SCOPE_SRC,new,e.Limits(),core,blob,r)
        with self.assertRaises(e.Ambiguous): self.comp(SCOPE_SRC,new)
        self.comp(SCOPE_SRC.replace(b'by assumption',b'by exact @first'),new)
        d.admit(d.decode(blob)[0]) # original proof remains mechanically valid
    def test_scope_order(self):
        a={'obligations':['a','b']}; b={'obligations':['b','a']}; self.assertEqual(self.comp('def t : Nat := 0',a),self.comp('def t : Nat := 0',b))
    def test_obligations_unverified(self): self.assertEqual(self.comp('def t : Nat := 0',{'obligations':['external meaning']})[2]['external_obligations'][0]['status'],'UNVERIFIED')
    def test_source_change(self):
        raw=b'def t : Nat := 0'; core,blob,r=self.comp(raw)
        with self.assertRaises(e.Stale): e.verify_bundle(raw+b' -- comment',None,e.Limits(),core,blob,r)
    def test_tampered_receipt(self):
        raw=b'def t : Nat := 0'; core,blob,r=self.comp(raw); r['records'][0]['context_prefix_sha256']='fake'
        with self.assertRaises(s.Reject): e.verify_bundle(raw,None,e.Limits(),core,blob,r)
    def test_tampered_blob(self):
        raw=b'def t : Nat := 0'; core,blob,r=self.comp(raw)
        with self.assertRaises(s.Reject): e.verify_bundle(raw,None,e.Limits(),core,blob+b'x',r)
    def test_receipt_span(self):
        raw='-- λ\ndef t : Nat := 0\n'; r=self.comp(raw)[2]['records'][0]; a,b=r['span_chars']; self.assertEqual(e.digest(raw[a:b].encode()),r['source_slice_sha256'])
    def test_dependency_trace(self):
        r=self.comp('def t : Nat := 0\ndef u : Nat := t')[2]['records']; self.assertEqual(r[1]['direct_dependencies']['t'],r[0]['declaration_sha256'])
    def test_budget(self):
        with self.assertRaises(e.Abstain): self.comp(ID+'def t : Nat := sid 2',lim=replace(e.Limits(),max_trials=1))
    def test_work_budget(self):
        with self.assertRaises(e.Abstain): self.comp('def t : Nat := 0',lim=replace(e.Limits(),steps=1))
    def test_total_budget(self):
        with self.assertRaises(e.Abstain): self.comp('def t : Nat := 0',lim=replace(e.Limits(),max_total_work=1))
    def test_token_budget(self):
        with self.assertRaises(e.Abstain): self.comp('def t : Nat := 0',lim=replace(e.Limits(),max_tokens=3))
    def test_numeral_budget(self):
        with self.assertRaises(e.Abstain): self.comp('def t : Nat := 999')
    def test_depth_budget(self):
        with self.assertRaises(e.Abstain): self.comp('def t : Nat := '+'('*100+'0'+')'*100)
    def test_receipt_budget(self):
        with self.assertRaises(e.Abstain): self.comp('def t : Nat := 0',lim=replace(e.Limits(),max_receipt_bytes=10))
    def test_seeded_terms(self):
        for seed in range(101,110):
            rng=random.Random(seed)
            for _ in range(5):
                n=rng.randrange(12); env=self.env(ID+f'def t : Nat := sid {n}'); q=s.const('Nat.zero')
                for _ in range(n): q=s.app(s.const('Nat.succ'),q)
                self.assertEqual(env['t'].value,s.app(s.app(s.const('sid'),s.const('Nat')),q))
    def test_residual(self):
        self.assertEqual(e.residual_conflicts({'a'},[{'a','b'},{'b','c'},{'c','d'}]),{frozenset({'b','c'}),frozenset({'c','d'})}); self.assertEqual(set(e.minimal_repairs({'a'},[{'a','b'},{'b','c'},{'c','d'}])),{frozenset({'c'}),frozenset({'b','d'})})
    def test_seeded_residual(self):
        for seed in range(101,110):
            rng=random.Random(seed); universe=list('abcde')
            for _ in range(8):
                edges=[set(rng.sample(universe,rng.randrange(1,5))) for _ in range(5)]; p=set(rng.sample(universe,2)); got=set(e.minimal_repairs(p,edges)); brute=[]
                for size in range(6):
                    for a in itertools.combinations(universe,size):
                        a=frozenset(a)
                        if all((a|p)&x for x in edges) and not any(b<=a for b in brute): brute.append(a)
                self.assertEqual(got,set(brute))
    def test_empty_conflict(self): self.assertEqual(e.minimal_repairs(set(),[set()]),[])
    def test_atomic_failed_cli(self):
        with tempfile.TemporaryDirectory() as td:
            f=Path(td)/'bad.sl5'; f.write_text('def bad : Nat := Prop'); out=Path(td)/'out'; p=subprocess.run([sys.executable,str(HERE/'seedlean_elab.py'),'compile',str(f),'-o',str(out)],capture_output=True); self.assertEqual(p.returncode,1); self.assertFalse(out.exists())
    def test_cli_replay_disk(self):
        with tempfile.TemporaryDirectory() as td:
            out=Path(td)/'out'; args=[sys.executable,str(HERE/'seedlean_elab.py')]; source=str(HERE/'semantic_demo.sl5'); self.assertEqual(subprocess.run(args+['compile',source,'-o',str(out)],capture_output=True).returncode,0); self.assertEqual(subprocess.run(args+['verify',source,str(out),'--mode','disk'],capture_output=True).returncode,0)
if __name__=='__main__': unittest.main()
