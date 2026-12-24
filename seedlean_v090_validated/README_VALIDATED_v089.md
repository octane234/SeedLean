# SeedLean v0.8.9 — Validated reported native subject reduction

The uploaded Windows receipt for the option-removal hotfix was independently
checked for exact plan/source identity, the previously validated core hash,
new subject core hash, all nine stages and 28 new axiom records, logs, marker
order, zero Lean diagnostics, allowed axioms and receipt fields. All 80 new
examples and all 28 new theorem audits passed as reported. The new native
stage time sum reported was 63.34433260001242 s. All 636 option-hotfix ZIP
members are retained byte-for-byte, including both rejected candidates and
their documented root diagnostics, previous historical native receipts and
original manifests. Nothing in the final validated revision alters the
option-hotfix Lean source or proof logic.

Cumulative formal evidence: 352 theorem audits, 75 axiom-free theorems,
0 sorryAx dependencies, 2223 examples (2143 historical + 80 new). The 71
historical stages were not rerun as part of the nine new stages. The
receipt is not a cryptographic attestation, and native execution was not
independently repeated in the packaging environment.

In the unchanged frozen declarative calculus, general directed RawStep
subject reduction, its reflexive-transitive closure Reduces, and iota
preservation hold for CheckedEnv and WellFormedCtx. Context conversion
holds for the declarationwise formed-conversion relation CtxConvertible.
No locally supplied target typing witness is required for general directed
subject reduction. Unchecked environments, unformed contexts and reverse
untyped conversion are outside the theorem; retained counterexamples show
why dropping hypotheses is not generally justified. Full normalization,
Python implementation soundness and external semantic meaning remain
unproven/unverified. The bounded Python checker remains primitive-only.
The preserved local benchmark passes deterministic/median consistency;
a separate Windows benchmark was not supplied.

Verification from this extracted folder:
    py -3 verify_release_v089_validated.py
    py -3 verify_windows_evidence_v089.py

A fresh cumulative Python regression run passed all 935 unittest methods
and all 31 theorem fingerprints replayed successfully.

Full optional checks:
    py -3 -m unittest discover
    py -3 replay_dependent080.py

The receipt is already included; there is no need to repeat native
execution. Preserve the successful Windows option-hotfix state (especially
SubjectCore.olean and the exact prior BinderCore.olean) as the native
baseline for the next extension.
