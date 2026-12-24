# SeedLean v0.8.4 — Typed Conversion and Subject Reduction Algebra
## Candidate, native Lean pending

All 342 files in the v0.8.3 validated package are retained byte-identically,
including preceding releases, 31 fingerprints, 150 native theorem audits,
original failed probe, successful native receipts, and benchmarks. The 25 new
theorem candidates and 175 new Lean examples must still be checked by Lean.
No frozen Python kernel or prior proof was modified.

## Mathematical boundary

The formal specification introduces pointwise substitution conversion, head
context replacement, transport under conversion, checked delta, dependent
argument conversion, a locally justified directional TypedStep, and TypedChain.

The central candidate is step_endpoints:
  CheckedEnv e AND TypedStep e g x y a
  IMPLIES HasType e g x a AND HasType e g y a AND Conv e x y.

TypedStep is a derivation-based local certificate relation (Prop-valued in Lean).
It contains no constructor that assumes the typing of the complete target.
It supports beta and checked delta and all six application, lambda and Pi
compound positions. Application argument reduction needs the codomain
formation premise; lambda-domain reduction needs body-type formation.
Changing a binder domain uses typed identity images and head-context
transport, not mere textual substitution. Context equivalence requires
both domains formed. A TypedStep is also a RawStep, but the inverse has
not been established. The raw relation includes iota; typed iota is not
established here. TypedChain composes steps at one type. Substitution of
chain endpoints preserves typed conversion; this is not preservation of
the same raw path. No general typing inversion, conversion injectivity,
regularity, confluence, normalization, raw subject reduction, universe
cumulativity or Python-refinement theorem is claimed.

An unchecked global declaration can type a constant via its declared type
while delta exposes an unbound variable; the checked-environment premise
is material. Reverse beta in raw conversion can introduce an erased
unbound argument; this cannot be accepted as a typed step or chain.
The scoped wrong-argument raw-beta example does not assert a general
non-typability theorem. New counterexamples are themselves Lean candidates.

## Executable checker

Primitive-only, exact source synthesis; each path independently replayed
with named, capture-avoiding replacement of the selected redex and a paired
check that off-path subtrees are identical. The exact synthesized type of
each target and its original claimed type are checked by both the frozen
kernel and independent semantic oracle. Target synthesis may abstain even
when a term is declaratively well typed. This checker is not a formal
refinement of TypedStep; it accepts finite checked beta paths, not delta
or iota. All context entries and claimed types must be formed. Strict
bounds limit parsed terms, path length, expanded substitution and logical
work; no hard RSS guarantee. The named oracle may construct a separate
bounded redex result. Failed later steps yield no partial acceptance.

## Local validation

- 781 Python regression tests (757 retained + 24 added).
- 31 existing fingerprints replayed; exact JSON equality, including 2
  exact-supported and 29 exact abstention closures.
- 102 positive typed requests including six positions and two
  conversion-needed steps; 11 negative requests rejected or abstained.
- 288 independent named raw-beta syntax cases (nine fixed seeds).
- 175 new generated Lean examples (102 typed chains, 72 raw syntax
  witnesses, one checked delta example); native pending.
- 25 new theorem candidates, 175 cumulative audits and 1606 cumulative
  examples if all native checks succeed.
- Native candidate source and stage plan are pinned by SHA-256.

## Windows PowerShell

Extract into a fresh directory. Run:

    cd "$HOME\Projects\seedlean_v084"
    py -3 verify_release_v084.py
    py -3 -m unittest discover
    py -3 reduction_audit.py check
    py -3 seedlean_reduction.py reduction_dependent_demo.json --compact

The last command should report DUAL_ACCEPT with one conversion-needed step,
while the native reduction specification remains NATIVE_PENDING.

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    & $Lean436 --version
    py -3 reduction_audit.py native --lean-exe "$Lean436" --timeout 1800 --state windows_reduction_v084_state --receipt windows_reduction_v084.json

The 36-stage audit compiles the exact validated predecessor core plus new
proofs; reruns all 524 prior binder examples as exact imported batches
and all 175 new examples as 11 new batches. The original 907 pre-binder
examples run in the core. All 150 historical audit reports must agree.
All new audits, markers and absence of warnings/errors/sorryAx are
mandatory. Resume an ABSTAIN timeout with the identical command and state.
Stop on REJECT and preserve its logs; never convert a marker or timeout
into acceptance. The default local subprocess budget is 1800 seconds;
adjust between 1 and 7200 as needed. Small verification/cleanup overhead
is possible. AI-side token limits do not restrict local execution.
This runner and candidate proofs were not executed with Lean here;
the corrected mathematical claims remain pending until native success.

Optional Windows measurements:

    py -3 benchmark_reduction084.py --repeats 3 | Out-File -Encoding utf8 windows_reduction_benchmark_v084.json
    py -3 verify_reduction_benchmark084.py windows_reduction_benchmark_v084.json

Upload the native receipt and benchmark after completion.
The benchmark compares syntax replay which retains all term snapshots to
syntax replay which streams only the current/next term. Both hash all
endpoints and check named redex plus paired contexts. End-to-end typed
replay is separately measured. The 48-step local test shows a lower
traced allocation peak for streaming but slower reported median time;
there is no universal time/memory superiority. Measurements exclude
prebuilt input, include replay and hash work, and are not process RSS or
native Lean measurements.

Native receipt consistency checks are not signed attestations and do not
prove execution occurred. General raw subject reduction and Python
implementation soundness remain UNPROVEN; external meaning UNVERIFIED.
