# SeedLean v0.7.0 — Formal kernel verification: restricted foundation

This release adds a Lean mathematical specification and a differential assurance suite, not a replacement for the frozen Python kernel. The complete v0.6.1 payload is preserved byte for byte. No prior archive is modified.

## Status and evidence boundary

* User-supplied Windows Lean 4.36.0 screenshots report native acceptance of the v0.6.1 shared arithmetic audit: 45 declarations, 31 theorems, 557 unique nodes, 21,596 original kernel work units, 27,235 independent NbE units, about 9.5004561 s. This is prior native interoperability evidence, **not verification of the new formal specification**.
* Python tests and deterministic checks are executed locally. Native Lean is not installed in the build environment and installation is blocked by unavailable network resolution. All 27 named Lean theorems and 233 generated concrete examples are **UNVERIFIED proof candidates** until Lean checks them. The runner never emits an acceptance receipt if Lean is unavailable, times out or reports an error.
* The complete Python checker is **not formally verified**. The declarative model is a restricted specification; its correspondence to the Python implementation remains a proof obligation. No general Lean or Mathlib compatibility, type-theoretic consistency, normalization, or full soundness is claimed.

## Contents

- `SeedLeanFormal.lean`: de Bruijn terms, scope, lifting, capture-avoiding substitution, fixed universes and natural-number recursor schema, beta/delta/iota conversion, declarative typing and admission. Includes a decidable simply typed Nat/arrow sublanguage and candidate soundness theorems for its inference and empty-environment admission. No axioms, sorry, admit or native_decide in the mathematical source.
- `FormalAudit.lean`: exact generated combined source with 233 concrete examples: 45 structural preflight examples, 90 lift/substitution examples, 4 recursor-schema examples, 90 simply typed inference examples, and 4 structural controls.
- `formal_model.py`: independent named-binder reference operations, bottom-up minimal scope calculation and simple type inference.
- `formal_audit.py`: differential audit, deterministic fixture generation and fail-closed Lean 4.36.0 runner. The runner checks process exit, diagnostics, ordered named axiom audits and both completion markers. Standard Lean axioms propext, Classical.choice and Quot.sound are allowed and explicitly recorded in the transcript; sorryAx or other axioms fail. The executable is trusted, and these checks are not an adversarial sandbox.
- `test_formal.py`: new regression controls, including forged/incomplete transcript tests and missing executable abstention.
- `formal_audit_results.json`, `formal_benchmark.json`: executed Python checks and timings.
- `formal_obligations.json`: named proof obligations and remaining gaps.
- `windows_native_v061_attestation.json`: prior screenshot-derived native evidence, not a generated native receipt.


## Mathematical boundaries

`Scoped n t` means every de Bruijn occurrence is bound at ambient depth n. Domains are outside the new binder; bodies are under depth n+1. `lift` models nonnegative shifts only; the Python signed-shift API is not proven. Substitution removes the binder at depth d while keeping d inner binders and n outer binders. The candidate `subst_scope` states that a body scoped at n+d+1 and an argument scoped at n yield a result scoped at n+d. Scope preservation is not typing preservation.

The root beta and iota rules preserve scope in their forward direction. Symmetric untyped conversion does not: `((λ x:Nat. zero) #0)` beta-reduces to zero while containing an unbound variable. Both Python admission algorithms reject the ill-scoped term. The declarative `Conv` intentionally has untyped intermediates. Full subject reduction, a well-formed context/environment theorem, conversion soundness/completeness and normalization remain open. The universe model uses arbitrary natural levels; production input ceilings, identifier validation and resource limits are outside the mathematical model.

`Admissible` assumes a typing derivation; `admission_has_type` is just a projection, not algorithmic soundness. The substantive restricted candidate `simpleInfer_sound` instead relates an executable Nat/arrow inference function to the declarative dependent typing judgment, and `simpleAdmission_sound` derives empty-environment definition admission. It excludes dependent types, propositions, universes as terms, general global definitions, recursor applications and conversion search. The primitive schemas and reduction rules are represented separately in the larger model. The full frozen Python `infer`, `equal`, `whnf`, `add` and NbE algorithms are NOT proven correct by these restricted theorems.

## Windows commands

Extract into `Projects\seedlean_v07` beside the other versions, then:

```powershell
cd "$HOME\Projects\seedlean_v07"
py -3 verify_release_v07.py
py -3 -m unittest -v
py -3 formal_audit.py check | Tee-Object windows_formal_python.json
lean --version
py -3 formal_audit.py native --timeout 420 --receipt windows_formal_v07.json
```

The last command is the critical native validation. Expected **only if Lean actually accepts every obligation**: `"formal_specification": "ACCEPT"`, with 27 theorem names. Use a fresh receipt name on repeat. A failure may indicate a proof script or model problem; send the diagnostics without treating it as a refutation of the original SeedLean proofs. Direct inspection: `lean FormalAudit.lean`; the CLI regenerates this file from frozen inputs rather than trusting a stored marker. Axioms are shown via `#print axioms`.

Optional: `py -3 benchmark_formal.py | Tee-Object windows_formal_benchmark.json`. Measurements exclude the prebuilt input structures, include traced temporary Python allocations, and are not total process memory or native Lean timing.

Recheck the previous native bridge independently if needed: `py -3 seedlean_direct.py export arithmetic.sld -o formal_bridge_v07` then `py -3 seedlean_direct.py verify arithmetic.sld formal_bridge_v07 --oracle --lean --timeout 420 --native-receipt windows_bridge_v07.json`. Those results establish interoperability for the finite arithmetic certificate, not a universal theorem about the implementation.
