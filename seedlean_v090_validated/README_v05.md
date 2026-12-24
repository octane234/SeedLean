# SeedLean v0.5.0 — Semantic Elaboration

A restricted, Lean-inspired surface language over the unchanged SeedLean 0.2
kernel, 0.3 DAG format, 0.4 stream checker and 0.4.1 metadata verifier.
All 65 files from the v0.4.1 ZIP are copied byte-for-byte into this release;
its original README.md, SHA256SUMS.txt and verify_release.py remain unchanged.
This file is the v0.5 guide. Use verify_release_v05.py for the new manifest.
Python 3.10+ with the standard library is expected; Linux was tested. Windows
commands below use the Python launcher. No external dependencies are required.

## Quick start (PowerShell)

```powershell
cd "$HOME\Projects\seedlean_v05"
py -3 verify_release_v05.py
py -3 -m unittest -v
py -3 seedlean_elab.py --version
py -3 seedlean_elab.py compile semantic_demo.sl5 -o demo_v05_bundle
py -3 seedlean_elab.py verify semantic_demo.sl5 demo_v05_bundle --mode disk
py -3 seedlean_elab.py compile arithmetic.sl5 -o arithmetic_v05_bundle
py -3 seedlean_elab.py verify arithmetic.sl5 arithmetic_v05_bundle --mode full
py -3 seedlean_meta.py check arithmetic_v05_bundle/certificate.sld --mode disk
py -3 replay_elab.py
py -3 benchmark_elab.py --max-scale 0 | Tee-Object windows_elab_library.json
py -3 benchmark_elab.py --max-scale 128 --fixture repeat_128 --repeats 1 --memory-repeats 1 --process-repeats 0 | Tee-Object windows_elab_scale.json
```

Use `python3` instead of `py -3` on Linux. Output bundle directories must not
already exist; choose new names for subsequent compilations. The demo has 9
declarations and 5 theorems. The arithmetic fixture has 45 declarations and
31 theorems; its compiled DAG is byte-identical to the original 3,157-byte
arithmetic.sld. All original fingerprints and 21,596 kernel work units match.

## Language

```lean
-- comments
 def sid {A : Type} (x : A) : A := x
 def three : Nat := sid 3
 def explicit_three : Nat := @sid Nat 3
 theorem identity5 (P : Prop) (h : P) : P := by exact h
 theorem implication5 : forall (P : Prop) (Q : Prop), (P -> Q) -> P -> Q := by
   intro P Q f h
   exact f h
```

The grammar supports typed declaration binders, `Prop`, `Type` (= Sort 1),
`Sort 0..9999`, right-associative `->`, `forall`, `fun`, application, parentheses,
small Nat numerals, ASCII identifiers and selected Unicode (`∀`, `λ`, `→`).
`@` bypasses automatic implicit insertion; lexical resolution still applies.
`{A : Type}` declares a leading implicit argument; it is erased to an explicit
Pi/lambda in the certificate. Only leading implicit binders are supported.
No general Lean parser, imports, overloaded notation, infix arithmetic,
metavariable solver, typeclasses, macros, induction tactic, arbitrary recursive
definitions or new inductive types. Use checked `Nat.rec.u` explicitly.

Tactics: `intro` (one or more names), `exact` (one expression), `assumption`
(unique local or explicitly scoped global witness), `rfl` (explicit Eq goal,
requires a checked declaration named eq_refl, its application is checked).
Separate tactics with whitespace/newlines or semicolons. There is no unchecked
admission, `sorry`, `admit`, or `axiom` facility. A tactic must solve the entire
remaining goal. `rfl` is not a primitive equality oracle.

## Restricted implicit inference

For a declared leading implicit prefix, the elaborator enumerates a finite
syntactic candidate set drawn from the expected type, local variables/types,
explicit argument terms/types and optional scope candidates. It traverses
application children and binder domains but never binder bodies at the wrong
scope. Each candidate is type-checked and the resulting application is checked
against its expected type. A second structurally distinct successful candidate
is rejected even if definitionally equal. A syntactically unused implicit binder
is rejected. Zero solutions, unresolved constraints and ambiguity require `@`
explicit arguments or a rewritten expression. Explicit arguments to an inferred
application must be independently inferable. This search is incomplete: a unique
solution is unique only within the declared finite candidate enumeration, not
in the entire type theory. It is not general Lean implicit inference.

## Source-to-certificate transport

Each successful compile emits a new directory with `certificate.sl`,
`certificate.sld` and canonical `receipt.json`. The kernel checks every explicit
declaration, and the binary is decoded and checked again by the inherited checker.
The receipt binds source bytes, character-span hashes, prefix context hashes,
exact declaration and direct dependency hashes, implicit/tactic decisions,
statement fingerprints, implementation hashes, limits, scope and artifact hashes.
The context prefix recursively incorporates every earlier declaration and its
implicit signature. `verify` re-elaborates the entire source and requires exact
agreement before rechecking captured DAG bytes in full or disk mode. The receipt
is reproducibility evidence, not a digital signature or independent proof of
frontend correctness. Pin its hashes externally for authenticated provenance.

The optional scope JSON has `label`, `candidates` (visible global names or
Prop/Type) and `obligations` (human-readable external obligations). Candidates
are available only when already declared, except fixed primitives; unknown names
are rejected. External interpretation obligations are always marked UNVERIFIED.

### Scope-expansion example

```powershell
py -3 seedlean_elab.py compile scope_demo.sl5 --scope scope_old.json -o scope_v05_bundle
py -3 seedlean_elab.py verify scope_demo.sl5 scope_v05_bundle --scope scope_expanded.json
$LASTEXITCODE
# STALE, 3
py -3 seedlean_elab.py compile scope_demo.sl5 --scope scope_expanded.json -o ambiguous_v05_bundle
$LASTEXITCODE
# REJECT, 1; no bundle is created
py -3 seedlean_meta.py check scope_v05_bundle/certificate.sld --mode disk
# The old proof remains mechanically valid.
py -3 seedlean_elab.py compile scope_repaired.sl5 --scope scope_expanded.json -o repaired_v05_bundle
```

The old `assumption` tactic chose `first` from the only permitted global witness.
Expansion adds `second`; replay of the old semantic receipt is stale, and fresh
elaboration rejects the ambiguous tactic. Explicitly selecting `@first` restores
a deterministic interpretation. This is a concrete restricted instance of
scope-conditioned semantic assurance (SCSA), within Semantic Certificate
Transport (SCT), not a general semantic equivalence theorem. The conservative
policy invalidates the whole receipt on source/scope/profile/limit changes, even
harmless edits; it does not implement minimal incremental invalidation.

The research integration distinguishes mechanical validity, frontend replay,
external intended-meaning correspondence, and adequacy. Directional transport
would require separately justified intended-hypothesis => formal-hypothesis and
formal-conclusion => intended-conclusion bridges, neither inferred nor certified
by a source hash. The finite `residual_conflicts` / `minimal_repairs` helpers
implement the exact residual hitting-set criterion for *supplied* conflict
edges: old support P survives iff all expanded conflict edges hit P; additional
support A must hit each edge disjoint from P. No automatic conflict extraction
from arbitrary mathematics, no automatic semantic bridge proving, and no new
SCT E03 experiment. The archived SCT results are restricted finite evidence, not
a universally established theory. The helper's exponential enumeration is capped
by default at 16 candidate features and is not invoked by normal compilation.

## Resource behavior

Exit 0 ACCEPT; exit 1 REJECT (including ambiguity or malformed input);
exit 2 ABSTAIN (resource/recursion exhaustion); exit 3 STALE (receipt context
mismatch). A stale or exhausted check is not a mathematical refutation.
Compile `--max-trials`, `--steps`, `--max-bytes` can be restricted; verification
requires the same source contract. More Limits fields can be set via Python API.
The per-declaration elaborator and kernel have separate work budgets; total
work sums the first-pass elaborator and admission, not repeated checking,
receipt/hash computation or serialization. Limits are not OS-enforced RAM/CPU
ceilings. Source lexer, full elaboration environment, trace events and receipt
serialization are still in memory; only certificate verification can use the
existing disk-backed path. Receipt-size limits are checked after construction;
this is not an allocation cap. Source character offsets are Unicode code-point
indices, not byte offsets. SHA-256 is an integrity binding, not semantic proof.
The `render` utility takes trusted local core input, is not a bounded importer,
and prints explicit source; the rendered arithmetic library is less concise
than hand-written syntax. Frontend syntax and tactics remain outside the trusted
mathematical kernel; the original kernel is not formally verified.

## Validation and benchmarks

`elab_test_results.txt`: all 238 tests (183 frozen inherited + 55 new).
New tests include adversarial source rejection, independent text parser and
reference DAG decoder comparisons, original fingerprint checks, 45 seeded
numeric elaboration controls (101–109), 72 seeded residual conflict fixtures,
scope expansion, stale receipts, tampering, failed output atomicity and limits.
These reference checks validate representations and expected constructed terms;
there is no independent mathematical kernel or proof of frontend correctness.
`elab_replay_results.json`: two fresh-process three-file compiles each for the
demo and arithmetic, four full/disk verification replays per fixture and scope
expansion/repair exit-code controls. `elab_library_benchmark.json`: library trials
(3 timing, 2 traced memory, 1 fresh process); `elab_benchmark.json`: exploratory
single-trial library and repeat_128 scaling; no measured 512 fixture because the
initial combined benchmark timed out without saving. The benchmark driver can
run one fixture at a time with `--fixture repeat_512` (may be slow). All process
peaks include interpreter/imports; tracemalloc excludes native allocations.
Returned objects differ between compile/replay and check-only modes. A prebuilt
receipt replay excludes already resident inputs. Measurements are not additive.
The receipt is considerably larger than the proof certificate; this is an
explicit semantic provenance cost, not a space-saving claim. Earlier Windows
and Linux benchmarks are preserved as inherited files, not rerun for v0.5.
