#!/usr/bin/env python3
"""SeedLean 0.2: small, axiom-free, Lean-inspired dependent proof checker."""
import argparse
import hashlib
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

VERSION = '0.2.0'
NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_.-]*\Z')
RESERVED = {'def', 'theorem', 'Pi', 'lam', 'Sort', 'Prop'}

class Reject(Exception):
    pass

class Budget:
    def __init__(self, limit=500_000):
        self.left = limit
        self.used = 0
    def tick(self):
        if self.left <= 0:
            raise Reject('resource budget exhausted (not a proof of invalidity)')
        self.left -= 1
        self.used += 1

# Terms: ('s', level), ('v', index), ('c', name), ('p'/'l', domain, body), ('a', fn, arg).
# De Bruijn indices make alpha-equivalence structural and prevent name capture.
def sort(n): return ('s', n)
def var(n): return ('v', n)
def const(n): return ('c', n)
def pi(a, b): return ('p', a, b)
def lam(a, b): return ('l', a, b)
def app(f, a): return ('a', f, a)

def shift(t, amount, cutoff=0, budget=None):
    if budget is not None: budget.tick()
    k = t[0]
    if k == 'v':
        n = t[1] + amount if t[1] >= cutoff else t[1]
        if n < 0: raise Reject('invalid de Bruijn shift')
        return var(n)
    if k in ('s', 'c'): return t
    if k in ('p', 'l'):
        return (k, shift(t[1], amount, cutoff, budget), shift(t[2], amount, cutoff+1, budget))
    return app(shift(t[1], amount, cutoff, budget), shift(t[2], amount, cutoff, budget))

def instantiate(body, arg, budget, depth=0):
    """Capture-avoiding substitution of the outermost binder, removing it."""
    budget.tick()
    k = body[0]
    if k == 'v':
        i = body[1]
        if i == depth: return shift(arg, depth, budget=budget)
        return var(i-1) if i > depth else body
    if k in ('s', 'c'): return body
    if k in ('p', 'l'):
        return (k, instantiate(body[1], arg, budget, depth), instantiate(body[2], arg, budget, depth+1))
    return app(instantiate(body[1], arg, budget, depth), instantiate(body[2], arg, budget, depth))

@dataclass(frozen=True)
class Decl:
    kind: str
    typ: tuple
    value: tuple

# Fixed kernel primitives, not user-declarable axioms. Recursors are
# universe-indexed; the same checked schema is instantiated at each level.
NAT_PROFILE = 'Nat:Sort1;zero:Nat;succ:Nat->Nat;dependent-rec@0..9999;zero/base;succ/step(n,rec(n));v1'
REC_NAME = re.compile(r'Nat\.rec\.(0|[1-9][0-9]{0,3})\Z')

def reserved_primitive(n):
    return n in ('Nat', 'Nat.zero', 'Nat.succ') or n.startswith('Nat.rec.')

def primitive(n):
    return n in ('Nat', 'Nat.zero', 'Nat.succ') or REC_NAME.fullmatch(n) is not None

def primitive_type(n):
    if n == 'Nat': return sort(1)
    if n == 'Nat.zero': return const('Nat')
    if n == 'Nat.succ': return pi(const('Nat'), const('Nat'))
    m = REC_NAME.fullmatch(n)
    if m is None: raise Reject('unknown primitive: ' + n)
    # P : Nat -> Sort u, z : P zero, s : forall n, P n -> P (succ n).
    return term(next(forms([f'(Pi P (Pi n Nat (Sort {m[1]})) (Pi z (P Nat.zero) (Pi s (Pi n Nat (Pi ih (P n) (P (Nat.succ n)))) (Pi n Nat (P n)))))'])))

def recursor_args(t):
    # A saturated recursor has exactly four arguments. Extra arguments
    # are handled by the ordinary application/beta machinery.
    args = []
    for _ in range(4):
        if t[0] != 'a': return None
        args.append(t[2]); t = t[1]
    if t[0] == 'c' and REC_NAME.fullmatch(t[1]):
        return t, *reversed(args)
    return None

def validate_term(t, budget):
    # The source parser already produces this shape. Check it again at the
    # public admission boundary, including direct Python API calls.
    todo = [(t, 0)]
    while todo:
        t, depth = todo.pop(); budget.tick()
        if type(t) is not tuple or not t: raise Reject('malformed term')
        k = t[0]
        if k in ('s', 'v'):
            if len(t) != 2 or type(t[1]) is not int or t[1] < 0:
                raise Reject('malformed sort or variable')
            if k == 'v' and t[1] >= depth: raise Reject('unbound variable')
            if k == 's' and t[1] > 9999: raise Reject('sort exceeds input limit')
        elif k == 'c':
            if len(t) != 2 or not valid_name(t[1]): raise Reject('malformed constant')
        elif k in ('p', 'l', 'a'):
            if len(t) != 3: raise Reject('malformed compound term')
            todo.extend(((t[1], depth), (t[2], depth + (k in ('p','l')))))
        else: raise Reject('unknown term tag')

class Kernel:
    def __init__(self, steps=500_000):
        self.env = {}
        self.steps = steps
        self.budget = Budget(steps)
        self.total_steps = 0

    def whnf(self, t):
        # Weak-head normalization: unfold definitions and contract head beta-redexes.
        while True:
            self.budget.tick()
            k = t[0]
            if k == 'c':
                if primitive(t[1]): return t
                if t[1] not in self.env: raise Reject('unknown constant: ' + t[1])
                t = self.env[t[1]].value
            elif k == 'a':
                f = self.whnf(t[1])
                if f[0] == 'l':
                    t = instantiate(f[2], t[2], self.budget)
                    continue
                t = app(f, t[2])
                r = recursor_args(t)
                if r is None: return t
                rec, motive, base, step, n = r
                n = self.whnf(n)
                if n == const('Nat.zero'):
                    t = base
                elif n[0] == 'a' and n[1] == const('Nat.succ'):
                    pred = n[2]
                    smaller = app(app(app(app(rec, motive), base), step), pred)
                    t = app(app(step, pred), smaller)
                else:
                    return app(f, n)
            else: return t

    def equal(self, a, b):
        # Definitional equality: alpha, beta, delta; no eta or proof irrelevance.
        self.budget.tick()
        if a == b: return True
        a, b = self.whnf(a), self.whnf(b)
        if a == b: return True
        if a[0] != b[0]: return False
        if a[0] in ('p', 'l', 'a'):
            return self.equal(a[1], b[1]) and self.equal(a[2], b[2])
        return False

    def sort_of(self, t, ctx):
        s = self.whnf(self.infer(t, ctx))
        if s[0] != 's': raise Reject('expected a type (a term inhabiting a Sort)')
        return s[1]

    def infer(self, t, ctx=()):
        self.budget.tick()
        k = t[0]
        if k == 's': return sort(t[1]+1)
        if k == 'v':
            i = t[1]
            if not 0 <= i < len(ctx): raise Reject('unbound variable')
            return shift(ctx[i], i+1, budget=self.budget)
        if k == 'c':
            if primitive(t[1]): return primitive_type(t[1])
            if t[1] not in self.env: raise Reject('unknown constant: ' + t[1])
            return self.env[t[1]].typ
        if k == 'p':
            u = self.sort_of(t[1], ctx)
            v = self.sort_of(t[2], (t[1],)+ctx)
            return sort(0 if v == 0 else max(u, v))
        if k == 'l':
            self.sort_of(t[1], ctx)
            return pi(t[1], self.infer(t[2], (t[1],)+ctx))
        if k == 'a':
            ft = self.whnf(self.infer(t[1], ctx))
            if ft[0] != 'p': raise Reject('application of a non-function')
            self.check(t[2], ft[1], ctx)
            return instantiate(ft[2], t[2], self.budget)
        raise Reject('unknown term tag')

    def check(self, t, expected, ctx=()):
        actual = self.infer(t, ctx)
        if not self.equal(actual, expected):
            raise Reject('type mismatch: inferred ' + pretty(actual) + '; expected ' + pretty(expected))

    def add(self, name, decl):
        if not valid_name(name) or reserved_primitive(name): raise Reject('invalid or reserved declaration name')
        if name in self.env: raise Reject('duplicate declaration: ' + name)
        if not isinstance(decl, Decl) or decl.kind not in ('def','theorem'):
            raise Reject('only definitions and theorems can be admitted')
        self.budget = Budget(self.steps)
        validate_term(decl.typ, self.budget)
        validate_term(decl.value, self.budget)
        level = self.sort_of(decl.typ, ())
        if decl.kind == 'theorem' and level != 0:
            raise Reject('theorem statement must inhabit Prop')
        self.check(decl.value, decl.typ)
        self.total_steps += self.budget.used
        # Transactional: only checked declarations become available.
        self.env[name] = decl

# Tiny S-expression frontend. Top-level forms are yielded one at a time.
TOKEN = re.compile(r'[^\s();]+|[()]')
def forms(lines):
    stack = []
    for line_no, line in enumerate(lines, 1):
        for tok in TOKEN.findall(line.split(';', 1)[0]):
            if tok == '(':
                if len(stack) >= 150: raise Reject('syntax nesting limit exceeded')
                stack.append([])
            elif tok == ')':
                if not stack: raise Reject(f'line {line_no}: unexpected )')
                item = stack.pop()
                if stack: stack[-1].append(item)
                else: yield item
            else:
                if not stack: raise Reject(f'line {line_no}: expected top-level form')
                stack[-1].append(tok)
    if stack: raise Reject('unclosed parenthesis')

def valid_name(n):
    return isinstance(n, str) and NAME.fullmatch(n) and n not in RESERVED

def term(x, ctx=()):
    if isinstance(x, str):
        if x == 'Prop': return sort(0)
        if not valid_name(x): raise Reject('invalid identifier: ' + x)
        return var(ctx.index(x)) if x in ctx else const(x)
    if not x: raise Reject('empty expression')
    h = x[0]
    if h == 'Sort':
        if len(x) != 2 or not isinstance(x[1], str) or not re.fullmatch(r'[0-9]{1,4}', x[1]):
            raise Reject('Sort requires a nonnegative integer up to 9999')
        return sort(int(x[1]))
    if h in ('Pi', 'lam'):
        if len(x) != 4 or not valid_name(x[1]): raise Reject('expected (Pi/lam name domain body)')
        return (('p' if h == 'Pi' else 'l'), term(x[2], ctx), term(x[3], (x[1],)+ctx))
    if len(x) < 2: raise Reject('application needs a function and argument')
    out = term(h, ctx)
    for a in x[1:]: out = app(out, term(a, ctx))
    return out

def declaration(x):
    if len(x) != 4 or x[0] not in ('def', 'theorem') or not valid_name(x[1]):
        raise Reject('expected (def/theorem name type value); axioms are not supported')
    return x[1], Decl(x[0], term(x[2]), term(x[3]))

def dependencies(t):
    if t[0] == 'c': return {t[1]}
    if t[0] in ('p','l','a'): return dependencies(t[1]) | dependencies(t[2])
    return set()

def pretty(t, ctx=(), avoid=None):
    if avoid is None: avoid = dependencies(t)
    k = t[0]
    if k == 's': return 'Prop' if t[1] == 0 else f'(Sort {t[1]})'
    if k == 'v': return ctx[t[1]] if t[1] < len(ctx) else f'#{t[1]}'
    if k == 'c': return t[1]
    if k == 'a': return f'({pretty(t[1], ctx, avoid)} {pretty(t[2], ctx, avoid)})'
    i = len(ctx)
    while f'_b{i}' in avoid or f'_b{i}' in ctx: i += 1
    n = f'_b{i}'
    return f'({"Pi" if k == "p" else "lam"} {n} {pretty(t[1], ctx, avoid)} {pretty(t[2], (n,)+ctx, avoid)})'

def load(path, steps=500_000):
    k = Kernel(steps)
    with open(path, encoding='utf-8') as f:
        for x in forms(f):
            name, d = declaration(x)
            try: k.add(name, d)
            except Reject as exc: raise Reject(f'{name}: {exc}') from exc
    if not k.env: raise Reject('empty certificate')
    return k

def closure(k, roots, include_values=True):
    seen = set()
    todo = list(roots)
    while todo:
        n = todo.pop()
        if n in seen or primitive(n): continue
        if n not in k.env: raise Reject('unknown root: '+n)
        seen.add(n)
        d = k.env[n]
        todo.extend(dependencies(d.typ))
        if include_values: todo.extend(dependencies(d.value))
    return [n for n in k.env if n in seen]

def statement_digest(k, name):
    """Bind the theorem type AND exact meanings of constants referenced by it.
    Target proof excluded; referenced constants' checked bodies are included.
    """
    if name not in k.env: raise Reject('unknown target: '+name)
    d = k.env[name]
    if d.kind != 'theorem': raise Reject('target is not a theorem: '+name)
    names = sorted(closure(k, dependencies(d.typ)))
    obj = ['seedlean-statement-v1', name, d.typ, [[n,k.env[n].kind,k.env[n].typ,k.env[n].value] for n in names]]
    refs = dependencies(d.typ)
    for n in names:
        refs |= dependencies(k.env[n].typ) | dependencies(k.env[n].value)
    if any(primitive(n) for n in refs):
        obj[0] = 'seedlean-statement-v2'
        obj.append(NAT_PROFILE)
    return hashlib.sha256(json.dumps(obj, separators=(',',':'), ensure_ascii=True).encode()).hexdigest()

def packed(k, names):
    out = []
    for n in names:
        if n not in k.env: raise Reject('unknown or primitive root: '+n)
    for n in closure(k, names):
        d = k.env[n]
        out.append(f'({d.kind} {n} {pretty(d.typ)} {pretty(d.value)})\n')
    return ''.join(out)

def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--version', action='version', version=VERSION)
    p.add_argument('--steps', type=int, default=500_000, help='per-declaration logical work limit')
    sp = p.add_subparsers(dest='cmd', required=True)
    c = sp.add_parser('check'); c.add_argument('file'); c.add_argument('--expect', action='append', default=[], metavar='NAME=SHA256')
    c = sp.add_parser('digest'); c.add_argument('file'); c.add_argument('name')
    c = sp.add_parser('pack'); c.add_argument('file'); c.add_argument('names', nargs='+'); c.add_argument('-o','--output', required=True)
    a = p.parse_args(argv)
    try:
        if a.steps <= 0: raise Reject('steps must be positive')
        k = load(a.file, a.steps)
        if a.cmd == 'digest': print(statement_digest(k,a.name))
        elif a.cmd == 'pack':
            out = packed(k,a.names)
            if Path(a.file).resolve() == Path(a.output).resolve(): raise Reject('refusing to overwrite input')
            Path(a.output).write_bytes(out.encode("utf-8"))
            # Recheck emitted artifact, not just source.
            q = load(a.output,a.steps)
            for n in a.names:
                if k.env[n] != q.env[n]: raise Reject('pack changed target: '+n)
            print(f'PACKED {len(q.env)}/{len(k.env)} declarations; {len(out.encode())} bytes (UTF-8, LF)')
        else:
            for e in a.expect:
                n, sep, digest = e.partition('=')
                if not sep or not re.fullmatch(r'[0-9a-f]{64}', digest): raise Reject('expected NAME=lowercase SHA256')
                if statement_digest(k,n) != digest: raise Reject('statement digest mismatch: '+n)
            count = sum(d.kind == 'theorem' for d in k.env.values())
            print(f'ACCEPT: {len(k.env)} declarations; {count} theorems; 0 declared axioms; {k.total_steps} work units')
            for n,d in k.env.items():
                if d.kind == 'theorem': print(n, statement_digest(k,n))
        return 0
    except (Reject, OSError, UnicodeError, RecursionError, ValueError) as exc:
        print('REJECT:', str(exc) or type(exc).__name__, file=sys.stderr)
        return 1

if __name__ == '__main__': sys.exit(main())
