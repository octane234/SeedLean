# SeedLean v0.8 — Dependent Soundness Algebra (validated release)

This is the separate validated derivative of the original v0.8 and its
first formal hotfix. All 192 inherited v0.7.2 Windows-hotfix files, including
169 earlier frozen files, remain byte-identical. The original ZIPs are
unchanged. The earlier README, status and benchmark reports describe the
original candidates and their historical validation stages; this document
supersedes their pending-native status, not their technical boundaries.

## What was corrected

The first candidate failed native Lean checking. The first hotfix replaced
the exact_admission_sound proof with the proof-dependent Option.get form,
but Lean inferred AdmissionEvidence to be Prop, which Option cannot carry
as its element type. The final corrected source explicitly declares:

    structure AdmissionEvidence (e : Env) (n : String) (d : Decl) : Type where

This preserves the Admissible proof field, all 24 theorem statements, and
the successful proof obligations. No mathematical checking rule, Python
kernel, wire format, original fingerprint or native audit rule was changed.

## Evidence

- User's Windows Lean 4.36.0 run: ACCEPT, 27 baseline and 24 new theorem
  audits, all 233 baseline and 105 new examples; 34.44923729985021 seconds.
- All 51 axiom reports were present, in expected order, with all four
  completion markers; only propext, Quot.sound and Classical.choice
  occur. Six audited theorems have no axioms (three of the new ones).
  Neither exact_admission_sound nor exact_extension_sound uses sorryAx;
  both report propext and Quot.sound. No sorryAx-dependent audited theorem.
- Original uploaded Windows JSON is included without any byte changes.
  Source generation produced exactly 156055 bytes and SHA-256
  4e43ed9cff96157aa809ebbc72bbd254819f93ff26d7f8813ca412795fb6d317.
  Both transcript hashes, theorem lists, example count, ordered audit logs,
  axiom map and recorded status agree. The archived receipt is unsigned;
  consistency validation is not new native execution or cryptographic
  attestation of execution. Lean is unavailable in the packaging environment.
- Windows original v0.8 regression: 595/595 passed in 158.228 s.
  Final package Linux Python regression: 595/595 passed in 29.943 s.
  The 31 original fingerprints were reconstructed and checked again;
  identity and modus_ponens are the only exact-checker-supported closures.
- Twelve additional standalone adversarial receipt consistency controls
  rejected altered source, statuses, theorem count, version, transcript,
  axiom data, diagnostics, missing markers and invalid time.
  They are separate from the inherited 595-test regression suite.

## Windows PowerShell (inside the seedlean_v080_validated folder)

    py -3 verify_release_v080.py
    py -3 verify_native_receipt_v080.py
    py -3 audit_native_receipt_controls_v080.py

The second command reports receipt_consistency ACCEPT and
historical_native_dependent_specification ACCEPT with
native_execution_repeated_here false.

Optional fresh native verification:

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    py -3 dependent_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_dependent_v080_validated_fresh.json

Fresh receipt names must not already exist. The original unchanged
dependent_audit.py check and replay_dependent080.py report UNVERIFIED for
a *fresh* native run they did not perform, even though this package includes
a validated historical receipt.

## Limits

The specific Lean metatheorems and fixtures passed native compilation.
The proof-producing Lean exact checker is a restricted algorithm, and
its success implies the stated declarative admission judgment under its
premises. It does not cover general conversion search. Universal Python
implementation correspondence, dependent substitution, context weakening,
subject reduction, normalization, consistency and full kernel soundness
remain unproven. External meaning remains unverified. None of the new
results imply general Lean/Mathlib compatibility.

See README_v080.md for the original architecture and resource contracts,
README_formalfix_v080.md for the earlier failed correction attempt,
native_receipt_consistency_v080.json for the local consistency audit,
and dependent_contract_v080.json for machine-readable release boundaries.
