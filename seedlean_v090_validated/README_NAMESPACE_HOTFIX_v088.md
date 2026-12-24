# SeedLean v0.8.8 — namespace hotfix 1
The original Windows BinderCore native stage failed, with first observed
diagnostic at line 5004:18, "ambiguous identifier ClosedValues". Unknown
ClosedValues, Diamond, Steps, steps_diamond and checked_closed_values followed.
The failed axiom output cannot establish confluence. No valid receipt existed.
This candidate repair removes the ambiguous selective open and qualifies every
reference to the prior Parallel087 declarations with _root_.SeedLeanFormal.
No proof logic, intended theorem statement, calculus rules, fixtures, prior
receipts, accepted axiom set, or diagnostic policy are changed. All 559
candidate archive members are retained verbatim. The corrected core is the only
changed stage source; all 70 later stage sources are identical.

## Windows PowerShell
Extract in Projects to seedlean_v088_namespace_hotfix, keeping all prior folders.

    py -3 verify_release_v088_namespace_hotfix.py
    py -3 iota_audit_namespace_hotfix088.py check
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()

Run this enhanced diagnostic probe first. It imports the prior validated
Windows module (whose reported digest is pinned), audits the 35 new theorems,
and checks the 175 new examples. The probe never writes a native receipt.
A successful probe is necessary diagnostic evidence, not a substitute for the
full 71-stage run. Retain the complete log and upload it if there are errors.

    py -3 iota_audit_namespace_hotfix088.py probe --lean-exe "$Lean436" --timeout 1800 --prior-state "$HOME\Projects\seedlean_v087_refl_hotfix\windows_parallel_v087_refl_state" 2>&1 | Tee-Object -FilePath iota_namespace_probe.txt

If the prior core is missing or its digest differs, the probe will reject;
in that case run the fresh native audit instead. If the probe diagnoses proof
or fixture errors, stop and send the log rather than repeating native.

    py -3 iota_audit_namespace_hotfix088.py native --lean-exe "$Lean436" --timeout 3600 --state windows_iota_v088_namespace_state --receipt windows_iota_v088_namespace.json
    py -3 iota_audit_namespace_hotfix088.py receipt windows_iota_v088_namespace.json

Upload the successful receipt and existing Windows benchmark JSON. No benchmark
rerun is needed if already generated. Explicit soundness boundaries in
README_v088.md remain in force. The namespace correction has not been run in
native Lean here.
