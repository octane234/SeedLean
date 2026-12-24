# SeedLean v0.8.9 — Subject Reduction and Context Conversion (candidate)

The v0.8.8 validated namespace hotfix is the immutable baseline. Every one of its
581 ZIP members is included byte-for-byte. The v0.8.8 Windows receipt reports
71 successful native stages, 324 theorem audits, 75 axiom-free theorems, zero
sorryAx dependencies, and 2143 formal examples. Its receipt was checked for
consistency; it is not a cryptographic attestation.

## New mathematical targets

The unchanged declarative SeedLean calculus is used, without new typing or
conversion rules, axioms, admissions or target-typing assumptions.

* Declarationwise context conversion: context formation in both contexts,
  identity typed substitution, symmetry, and bidirectional transport.
* Canonical application inversion using v0.8.8 checked-environment typing
  uniqueness and Pi injectivity. Explicit coercions remain in the proof.
* Shift-gap cancellation, the dependent recursor telescope, canonical
  partial application types, and typed inversion modulo conversion.
* Root iota-zero and iota-successor preservation, including open motives and
  the recursively computed induction-hypothesis type.
* Induction on all ten constructors of the frozen RawStep: root beta,
  delta, both iota rules, and both positions of application, lambda, and Pi.
* Multi-step type preservation for Reduces; preservation of type formation;
  typed conversion from raw reduction plus a single source typing judgment.
* Counterexamples: reverse untyped beta can introduce an out-of-scope
  argument; unchecked global declarations can unfold to an unbound variable.

All 28 new theorems are **proof candidates pending native Lean**. The
80 new formal examples are candidates pending native execution. No proof
is silently accepted from Python or textual inspection. Expected cumulative
native totals on acceptance: 352 theorem audits and 2223 examples, of which
324 audits and 2143 examples are historical and not rerun by the new driver.

The central candidate is:
  RawStep e x y -> CheckedEnv e -> WellFormedCtx e g ->
  HasType e g x t -> HasType e g y t.
It is not a claim for arbitrary unchecked contexts/environments, symmetric
untyped conversion, normalization, or unrestricted Lean. The Python checker
is NOT a formal refinement of the declarative calculus. External meaning
remains unverified. Native execution was not available in the packaging
environment; the release is not called validated.

## Finite executable checks

seedlean_subject.py checks primitive-only paths with explicit beta/iota
contractions, verifies unchanged siblings, independently reconstructs
contracta (named beta / independently walked recursor application spine),
and checks every endpoint with the frozen kernel and the independent
level-based reference interpreter. Context conversion checks corresponding
tail-relative declaration types in both implementations and checks the
judgment in both contexts. This is deliberately not a general delta
implementation: the universal delta proof candidate is in Lean, with a
checked global native example. Python accepts conversion-only endpoints,
not just the exact-synthesis fragment.

54 positive requests and 15 adversarial requests are exercised. Formal fixture
generation uses exact source typing witnesses for the supported cases and
additional explicit context/delta/gap witnesses; Python-only converted-source
cases are not mislabeled as native examples. Twelve new unittest methods
cover fixtures, parser attacks, replay attacks, budgets and audit integrity.
The complete suite passed 924 methods; 31 fingerprints replayed. A final
proof-source/plan refinement was followed by a separate pass of all 12 new
methods. Timing and traced allocations use separate trials; native time and
hard RSS are not measured. Compact reports omit terms, not checks.

## PowerShell: run from the extracted seedlean_v089 directory

    py -3 verify_release_v089.py
    py -3 subject_audit.py check

The new native driver imports the exact BinderCore.olean from your previous
successful namespace-hotfix state. It copies and checks the module SHA-256,
requires the same reported Lean version, audits only new theorems, and
checks all new formal examples in eight batches. All old source, plan,
receipts, tests and fingerprints are retained. It is intentionally not a
claim of re-executing old stages on this run.

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    $Prior = "$HOME\Projects\seedlean_v088_namespace_hotfix\windows_iota_v088_namespace_state"
    py -3 subject_audit.py native --lean-exe "$Lean436" --prior-state "$Prior" --timeout 7200 --state windows_subject_v089_state --receipt windows_subject_v089.json

If your successful prior state has another name, use its actual directory.
Do not replace the old core with an unverified module or reuse an incompatible
checkpoint. If the prior module is missing or has another hash, stop and
provide the actual state/receipt so the correct baseline can be identified.

A timeout leaves successful checkpoints and failed attempt logs. Re-run the
same command to resume. To check only the proof core first, append
--proof-only; it writes a checkpoint, NOT a final receipt. Then remove the
flag and resume. A Lean diagnostic or nonzero exit rejects the stage,
including warning/error text despite any completion marker. Do not run the
receipt command until native exits successfully and creates the receipt.

    py -3 subject_audit.py receipt windows_subject_v089.json
    py -3 benchmark_subject089.py --repeats 3 | Out-File -Encoding utf8 windows_subject_benchmark_v089.json
    py -3 verify_subject_benchmark089.py windows_subject_benchmark_v089.json

Upload the successful native receipt and optionally the Windows benchmark.
If the core fails, send the first error diagnostics from the reported attempt
folder; downstream sorryAx reports are not the root diagnosis. No receipt
means native subject reduction remains UNVERIFIED.

For a full, unpartitioned reference source, SeedLean089_SubjectAudit.lean
contains the exact v0.8.8 corrected combined source followed by the v0.8.9
candidate and new examples. SubjectCore_v089.lean is the new proof module
used by the staged driver. Only the staged driver emits the new native
receipt; the combined source is not a substitute for it.
