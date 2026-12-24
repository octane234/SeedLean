# SeedLean v0.8.9 — Option removal hotfix (native pending)

The reported Windows lift hotfix audit lists all 28 theorem axiom records
without sorryAx, including lift_gap and the downstream raw subject
reduction proofs. However the native run rejected SubjectCore due to
"Unknown option pp.width" at line 319, so no valid receipt exists.
The diagnostic-only option was added by the previous hotfix; it is not a
mathematical proof failure. This release deletes exactly that one line.
It does not change any theorem proof or statement from the lift hotfix.
The proof repair, eight fixture batches, all expected audit records,
strict diagnostic/axiom rejection, and exact imported module verification
are unchanged. 623 files from the lift hotfix are preserved byte for byte.

Native Lean is not available in this environment. No native success is
claimed on screenshot evidence or Python tests. A fresh complete receipt
for the corrected revision is required. The prior rejected state is
retained, not migrated.

Run from the extracted seedlean_v089_option_hotfix folder:
    py -3 verify_release_v089_option_hotfix.py
    py -3 subject_audit_option_hotfix089.py check
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    $Prior = "$HOME\Projects\seedlean_v088_namespace_hotfix\windows_iota_v088_namespace_state"
    py -3 subject_audit_option_hotfix089.py native --lean-exe "$Lean436" --prior-state "$Prior" --timeout 7200 --state windows_subject_v089_option_state --receipt windows_subject_v089_option.json

If successful:
    py -3 subject_audit_option_hotfix089.py receipt windows_subject_v089_option.json

If it rejects, send the first diagnostic rather than trying to read a missing
receipt. No repeat of historical native stages or the unchanged finite benchmark
is necessary. Expected cumulative totals on success: 352 theorem audits and
2223 formal examples. General raw subject reduction remains pending and is
limited to checked environments and well-formed contexts. Python implementation
soundness and normalization remain unproven; external meaning is unverified.
