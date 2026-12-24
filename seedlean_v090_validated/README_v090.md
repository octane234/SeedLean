# SeedLean v0.9.0 — canonical normalization foundations (candidate)

This is an additive release extending the validated v0.8.9 subject-reduction
milestone. All 646 archived predecessor files are preserved byte-for-byte.
No earlier raw reduction, conversion, typing rule or theorem is replaced.

## New specification

28 candidate theorems, 148 Lean examples, 11 new stages (one core, ten
fixture batches). Prior evidence covers 352 theorem audits and 2,223
examples; success would yield 380 audits and 2,371 examples.

- Given two normal reduct witnesses in a checked environment, conversion
  holds exactly when their normal reducts are structurally equal.
- A reachable normal reduct preserves the original type under the previously
  established CheckedEnv / WellFormedCtx assumptions.
- No normal term has a root beta or zero/successor iota redex; a closed typed
  term cannot be a free variable.
- Natural numerals are raw-normal and well typed; their embedding is injective.
- The structurally recursive evaluator on the **closed zero/succ/add
  arithmetic grammar** computes an ordinary natural number. Its embedding
  into the unchanged calculus uses the actual Nat recursor for addition.
  The candidate proofs construct typing derivations and a finite directed
  raw reduction to the corresponding numeral, including actual beta/iota
  rules, not a new evaluation axiom.
- Under CheckedEnv this yields a unique canonical numeral and an exact
  arithmetic conversion decision. This is weak normalization (existence
  of a finite path), NOT strong normalization of every path.

Unproven: general normalization, strong normalization, full-calculus
canonicity, executable Python-to-declarative soundness, external meaning.
The unrestricted syntax includes terms outside the arithmetic grammar.
No global acceptance is inferred from passing tests or the proof probe.

## Local Python commands

```powershell
py -3 verify_release_v090.py
py -3 canonical_audit.py check
py -3 -m unittest discover
py -3 seedlean_canonical.py canonical_example_v090.json
py -3 replay_canonical090.py
```

Input is a strict JSON object with version, left and right. Each expression
is ["zero"], ["succ", expression] or ["add", left, right]. The bounded
Python verifier enforces size, depth, node, value and trace limits; compares
two structurally distinct evaluators and independently replays every specified
raw contraction using the frozen subject verifier. ACCEPT concerns only that
restricted verifier, not all terms. Unrecognized input rejects; resource
exhaustion abstains. The benchmark separates timing and traced allocations.

## Native Lean (Windows; Lean 4.36.0)

Preserve the successful v0.8.9 option-hotfix state; the new audit pins
both its SubjectCore.olean and BinderCore.olean. No historical proof is
claimed reexecuted by the new driver. Run the core-only probe first.
Do not edit the candidate sources or checkpoint files in-place.

```powershell
$env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
$Lean436 = (elan which lean).Trim()
$Prior = "$HOME\Projects\seedlean_v089_option_hotfix\windows_subject_v089_option_state"
py -3 canonical_audit.py native --lean-exe "$Lean436" --prior-state "$Prior" --timeout 7200 --state windows_canonical_v090_state --receipt windows_canonical_v090.json --proof-only
```

If the probe accepts, run the identical command without --proof-only.
The existing successful core checkpoint is reused. The timeout is a
generous local allowance, not the assistant's research-compute budget.
Full native acceptance requires every stage, clean diagnostics, exact marker
and axiom inventories, no sorryAx or unexpected axioms, and source/module
identity consistency. If a stage rejects, retain logs and stop; do not run
receipt on a missing file. Upload windows_canonical_v090.json after success.

```powershell
py -3 canonical_audit.py native --lean-exe "$Lean436" --prior-state "$Prior" --timeout 7200 --state windows_canonical_v090_state --receipt windows_canonical_v090.json
py -3 canonical_audit.py receipt windows_canonical_v090.json
py -3 benchmark_canonical090.py --repeats 3 | Out-File -Encoding utf8 windows_canonical_benchmark_v090.json
```

No successful native Lean run is claimed here. Receipt validation is consistency
checking, not cryptographic attestation. The native driver retains the prior
release's strict reject/abstain protocol and exact-state resumption.
