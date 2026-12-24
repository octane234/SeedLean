import io
import tempfile
import unittest
from pathlib import Path
import seedlean as s

HERE = Path(__file__).resolve().parent

def check(source, steps=500000):
    k = s.Kernel(steps)
    for x in s.forms(io.StringIO(source)):
        n,d = s.declaration(x)
        k.add(n,d)
    return k

class KernelTests(unittest.TestCase):
    def test_demo(self):
        k=s.load(HERE/'demo.sl')
        self.assertEqual(len(k.env),17)
        self.assertEqual(sum(d.kind=='theorem' for d in k.env.values()),12)
    def test_alpha(self):
        a=check('(theorem t (Pi P Prop (Pi x P P)) (lam P Prop (lam x P x)))')
        b=check('(theorem t (Pi Q Prop (Pi y Q Q)) (lam R Prop (lam z R z)))')
        self.assertEqual(a.env,b.env)
        self.assertEqual(s.statement_digest(a,'t'),s.statement_digest(b,'t'))
    def test_capture(self):
        k=check('''(def f (Pi A (Sort 1) (Pi x A (Pi y A A)))
          (lam A (Sort 1) (lam x A (lam y A x))))
          (def g (Pi A (Sort 1) (Pi x A (Pi y A A)))
          (lam A (Sort 1) (lam x A (lam y A (f A x y)))))''')
        self.assertTrue(k.equal(k.env['f'].value,k.env['g'].value))
    def test_shadowing(self):
        check('(theorem t (Pi P Prop (Pi x P (Pi y P P))) (lam P Prop (lam x P (lam x P x))))')
    def test_dependent_argument(self):
        check('''(def f (Pi A (Sort 1) (Pi P (Pi x A Prop) (Pi x A (Pi h (P x) (P x)))))
          (lam A (Sort 1) (lam P (Pi x A Prop) (lam x A (lam h (P x) h)))))''')
    def test_beta_delta(self):
        check('''(def I (Pi A (Sort 1) (Pi x A A)) (lam A (Sort 1) (lam x A x)))
          (theorem t (Pi P Prop (Pi p (I Prop P) P)) (lam P Prop (lam p P p)))''')
    def test_universe(self):
        check('(def u (Sort 2) (Sort 1))')
    def test_impredicativity(self):
        check('(def F Prop (Pi A (Sort 8) (Pi P Prop P)))')
    def test_wrong_proof(self):
        with self.assertRaises(s.Reject): check('(theorem t (Pi P Prop (Pi Q Prop (Pi p P Q))) (lam P Prop (lam Q Prop (lam p P p))))')
    def test_false(self):
        with self.assertRaises(s.Reject): check('(theorem false (Pi P Prop P) (lam P Prop P))')
    def test_universe_self(self):
        with self.assertRaises(s.Reject): check('(def u (Sort 1) (Sort 1))')
    def test_no_cumulativity(self):
        with self.assertRaises(s.Reject): check('(def u (Sort 3) Prop)')
    def test_axiom(self):
        with self.assertRaises(s.Reject): check('(axiom magic (Pi P Prop P))')
    def test_sorry(self):
        with self.assertRaises(s.Reject): check('(theorem t (Pi P Prop P) sorry)')
    def test_self_reference(self):
        with self.assertRaises(s.Reject): check('(def x Prop x)')
    def test_forward_reference(self):
        with self.assertRaises(s.Reject): check('(def x Prop y) (def y (Sort 1) Prop)')
    def test_duplicate(self):
        with self.assertRaises(s.Reject): check('(def x (Sort 1) Prop) (def x (Sort 1) Prop)')
    def test_application(self):
        with self.assertRaises(s.Reject): check('(def x Prop (Prop Prop))')
    def test_non_type(self):
        with self.assertRaises(s.Reject): check('(def x (Pi P Prop P) (lam P Prop P))')
    def test_not_prop(self):
        with self.assertRaises(s.Reject): check('(theorem x (Sort 1) Prop)')
    def test_bad_binder(self):
        with self.assertRaises(s.Reject): check('(def x (Sort 1) (lam Prop Prop Prop))')
    def test_bad_universe(self):
        with self.assertRaises(s.Reject): check('(def x (Sort -1) Prop)')
    def test_malformed(self):
        for source in ['(def x Prop', ')', 'hello', '(def x Prop ())']:
            with self.subTest(source=source), self.assertRaises(s.Reject): check(source)
    def test_budget(self):
        with self.assertRaisesRegex(s.Reject,'budget exhausted'): check('(def x (Sort 1) Prop)',1)
    def test_transaction(self):
        k=s.Kernel()
        with self.assertRaises(s.Reject): k.add('bad',s.Decl('theorem',s.sort(1),s.sort(0)))
        self.assertNotIn('bad',k.env)
    def test_pack(self):
        k=s.load(HERE/'demo.sl')
        q=check(s.packed(k,['and_swap']))
        self.assertEqual(list(q.env),['And','and_intro','and_left','and_right','and_swap'])
        self.assertEqual(s.statement_digest(k,'and_swap'),s.statement_digest(q,'and_swap'))
        self.assertEqual(k.env['and_swap'],q.env['and_swap'])
    def test_digest_definition_attack(self):
        tail='(theorem t (Pi P Prop (Pi h (F P) (F P))) (lam P Prop (lam h (F P) h)))'
        a=check('(def F (Pi P Prop Prop) (lam P Prop P))'+tail)
        b=check('(def F (Pi P Prop Prop) (lam P Prop (Pi q P P)))'+tail)
        self.assertNotEqual(s.statement_digest(a,'t'),s.statement_digest(b,'t'))
    def test_digest_target_attack(self):
        a=check('(theorem t (Pi P Prop (Pi p P P)) (lam P Prop (lam p P p)))')
        b=check('(theorem t (Pi P Prop (Pi p P (Pi q P P))) (lam P Prop (lam p P (lam q P q))))')
        self.assertNotEqual(s.statement_digest(a,'t'),s.statement_digest(b,'t'))
    def test_digest_proof_independence(self):
        typ='(Pi P Prop (Pi p P (Pi q P P)))'
        a=check(f'(theorem t {typ} (lam P Prop (lam p P (lam q P p))))')
        b=check(f'(theorem t {typ} (lam P Prop (lam p P (lam q P q))))')
        self.assertEqual(s.statement_digest(a,'t'),s.statement_digest(b,'t'))
    def test_pretty_no_capture(self):
        k=check('(def _b0 (Sort 1) Prop) (def f (Pi P Prop (Sort 1)) (lam P Prop _b0))')
        self.assertEqual(k.env,check(s.packed(k,['f'])).env)

if __name__=='__main__': unittest.main(verbosity=2)
