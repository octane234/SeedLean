"""Adversarial and constructive checks for v0.2; original suite is untouched."""
import random
import unittest
from pathlib import Path
import seedlean as s
from test_seedlean import check

HERE = Path(__file__).resolve().parent
Z = 'Nat.zero'
def nat(n): return '(Nat.succ '*n+Z+')'*n

def evaluate(k, expr):
    t = s.term(next(s.forms(['('+expr+')']))[0])
    k.budget = s.Budget(500_000)
    k.check(t,s.const('Nat'))
    n = 0
    while True:
        t = k.whnf(t)
        if t == s.const(Z): return n
        if t[0] != 'a' or t[1] != s.const('Nat.succ'):
            raise AssertionError('not a canonical natural number')
        n += 1; t = t[2]

class InductiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.k = s.load(HERE/'arithmetic.sl')
    def test_library(self):
        self.assertEqual(len(self.k.env),45)
        self.assertEqual(sum(d.kind=='theorem' for d in self.k.env.values()),31)
    def test_original_source(self):
        self.assertTrue((HERE/'arithmetic.sl').read_bytes().startswith((HERE/'demo.sl').read_bytes()))
    def test_zero(self): check('(def z Nat Nat.zero)')
    def test_successor(self): check('(def z Nat (Nat.succ Nat.zero))')
    def test_rec_zero(self):
        self.assertEqual(evaluate(self.k,'(add (Nat.succ Nat.zero) Nat.zero)'),1)
    def test_rec_successor(self):
        self.assertEqual(evaluate(self.k,'(add (Nat.succ Nat.zero) (Nat.succ Nat.zero))'),2)
    def test_python_oracle(self):
        # Independent arithmetic oracle: Python integers, 81 matched pairs,
        # each checked for add, multiply and predecessor.
        for seed in range(101,110):
            rng=random.Random(seed)
            for _ in range(9):
                x,y=rng.randrange(7),rng.randrange(7)
                with self.subTest(seed=seed,x=x,y=y):
                    self.assertEqual(evaluate(self.k,f'(add {nat(x)} {nat(y)})'),x+y)
                    self.assertEqual(evaluate(self.k,f'(mul {nat(x)} {nat(y)})'),x*y)
                    self.assertEqual(evaluate(self.k,f'(pred {nat(x)})'),max(0,x-1))
    def test_dependent_type_family(self):
        for n in range(5):
            self.k.budget=s.Budget()
            t=s.app(s.const('NatFamily'),s.term(Z) if not n else s.term(next(s.forms([nat(n)]))))
            expected=s.const('Nat') if not n else s.pi(s.const('Nat'),s.const('Nat'))
            self.assertTrue(self.k.equal(t,expected))
    def test_partial_rec(self):
        check('(def r (Pi P (Pi n Nat Prop) (Pi z (P Nat.zero) (Pi s (Pi n Nat (Pi h (P n) (P (Nat.succ n)))) (Pi n Nat (P n))))) Nat.rec.0)')
    def test_neutral_rec(self):
        # A stuck recursor is not definitionally equal to its base case.
        k=check('(def r (Pi n Nat Nat) (lam n Nat (Nat.rec.1 (lam x Nat Nat) Nat.zero (lam x Nat (lam h Nat (Nat.succ h))) n)))')
        self.assertFalse(k.equal(s.app(s.const('r'),s.var(0)),s.const(Z)))
    def test_distinct_constructors(self):
        self.assertFalse(self.k.equal(s.const(Z),s.app(s.const('Nat.succ'),s.const(Z))))
    def test_reserve_names(self):
        for n in ('Nat','Nat.zero','Nat.succ','Nat.rec.0','Nat.rec.1','Nat.rec.0001','Nat.rec.fake'):
            with self.subTest(n=n),self.assertRaises(s.Reject): check(f'(def {n} (Sort 1) Prop)')
    def test_bad_rec_levels(self):
        for n in ('Nat.rec.00','Nat.rec.-1','Nat.rec.10000','Nat.rec.foo'):
            with self.subTest(n=n),self.assertRaises(s.Reject): check(f'(def x Nat {n})')
    def test_wrong_motive(self):
        with self.assertRaises(s.Reject): check('(def x Nat (Nat.rec.1 (lam n Nat Nat.zero) Nat.zero (lam n Nat (lam h Nat h)) Nat.zero))')
    def test_wrong_universe(self):
        with self.assertRaises(s.Reject): check('(def x Nat (Nat.rec.0 (lam n Nat Nat) Nat.zero (lam n Nat (lam h Nat h)) Nat.zero))')
    def test_bad_base_even_at_successor(self):
        with self.assertRaises(s.Reject): check('(def x Nat (Nat.rec.1 (lam n Nat Nat) Prop (lam n Nat (lam h Nat Nat.zero)) (Nat.succ Nat.zero)))')
    def test_bad_step_even_at_zero(self):
        with self.assertRaises(s.Reject): check('(def x Nat (Nat.rec.1 (lam n Nat Nat) Nat.zero (lam n Nat (lam h Nat Prop)) Nat.zero))')
    def test_bad_scrutinee(self):
        with self.assertRaises(s.Reject): check('(def x Nat (Nat.rec.1 (lam n Nat Nat) Nat.zero (lam n Nat (lam h Nat h)) Prop))')
    def test_invalid_dependent_step(self):
        with self.assertRaises(s.Reject): check('''(def F (Pi n Nat (Sort 1)) (lam n Nat (Nat.rec.2 (lam k Nat (Sort 1)) Nat (lam k Nat (lam r (Sort 1) (Pi x Nat Nat))) n)))
        (def bad (Pi n Nat (F n)) (lam n Nat (Nat.rec.1 F Nat.zero (lam k Nat (lam ih (F k) Nat.zero)) n)))''')
    def test_false_arithmetic(self):
        src=(HERE/'arithmetic.sl').read_text()
        with self.assertRaises(s.Reject): check(src+'\n(theorem bad (Eq Nat (add one one) one) (eq_refl Nat one))')
    def test_false_induction(self):
        src=(HERE/'arithmetic.sl').read_text()
        with self.assertRaises(s.Reject): check(src+'\n(theorem bad False (Nat.rec.0 (lam n Nat False) Nat.zero (lam n Nat (lam h False h)) Nat.zero))')
    def test_recursive_escape(self):
        with self.assertRaises(s.Reject): check('(def loop (Pi n Nat Nat) (lam n Nat (loop n)))')
    def test_raw_negative_sort(self):
        with self.assertRaises(s.Reject): s.Kernel().add('bad',s.Decl('def',s.sort(0),s.sort(-1)))
    def test_raw_bad_kind(self):
        with self.assertRaises(s.Reject): s.Kernel().add('bad',s.Decl('axiom',s.sort(1),s.sort(0)))
    def test_raw_invalid_variable(self):
        with self.assertRaises(s.Reject): s.Kernel().add('bad',s.Decl('def',s.const('Nat'),s.var(-1)))
    def test_raw_malformed(self):
        with self.assertRaises(s.Reject): s.Kernel().add('bad',s.Decl('def',s.const('Nat'),('a',)))
    def test_transaction_on_bad_step(self):
        k=s.Kernel(); n,d=s.declaration(next(s.forms(['(def x Nat (Nat.rec.1 (lam n Nat Nat) Nat.zero (lam n Nat (lam h Nat Prop)) Nat.zero))'])))
        with self.assertRaises(s.Reject): k.add(n,d)
        self.assertNotIn(n,k.env)
    def test_budget_on_reduction(self):
        k=s.load(HERE/'arithmetic.sl'); k.budget=s.Budget(30)
        with self.assertRaisesRegex(s.Reject,'budget exhausted'):
            k.whnf(s.app(s.app(s.const('mul'),s.const('two')),s.const('two')))
    def test_pack_and_digest(self):
        for n in ('add_comm','add_assoc','zero_ne_succ','family_succ'):
            with self.subTest(n=n):
                q=check(s.packed(self.k,[n]))
                self.assertEqual(q.env[n],self.k.env[n]); self.assertEqual(s.statement_digest(q,n),s.statement_digest(self.k,n))
    def test_primitive_root(self):
        with self.assertRaises(s.Reject): s.packed(self.k,['Nat'])
    def test_profile_bound(self):
        original=s.NAT_PROFILE
        old=s.statement_digest(self.k,'add_comm'); legacy=s.statement_digest(self.k,'and_swap')
        try:
            s.NAT_PROFILE += ';changed'
            self.assertNotEqual(old,s.statement_digest(self.k,'add_comm'))
            self.assertEqual(legacy,s.statement_digest(self.k,'and_swap'))
        finally: s.NAT_PROFILE=original
    def test_all_legacy_digests(self):
        # Exact v0.1 digests are recorded in the original release output.
        old=dict(line.split() for line in (HERE/'v01_demo_results.txt').read_text().splitlines()[1:])
        self.assertEqual(old,{n:s.statement_digest(self.k,n) for n in old})

if __name__=='__main__': unittest.main(verbosity=2)
