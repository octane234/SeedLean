# SeedLean v0.8.7 — reflexivity case arity hotfix 2

The first hotfix's Windows run removed the displayed sorryAx dependencies, but the native
audit rejected five explicit induction-case binder names, with diagnostic
"Too many variable names provided at alternative 'refl': 1 provided, but 0 expected"
at BinderCore.lean lines 4642, 4649, 4655, 4667, 4922. No accepted receipt exists yet.

This package removes the unused name t from those exact five Steps.refl alternatives:
steps_trans, steps_map, strip, steps_diamond, bd_reduces_pi_projection.
BDConv.refl cases are unchanged. The theorem statements, imports, bodies otherwise,
calculus, diagnostic policy, audited declarations and prior receipts are not modified.
All 515 first-hotfix files are preserved byte-for-byte, including their previous
unverified status. The new core is ten bytes shorter, and all 59 other stage sources
are unchanged. Do not reuse the failed first-hotfix state with this new core.

## PowerShell

Extract in Projects to seedlean_v087_refl_hotfix. Keep all prior directories.

    py -3 verify_release_v087_refl_hotfix.py
    py -3 parallel_audit_refl_hotfix087.py check
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    py -3 parallel_audit_refl_hotfix087.py native --lean-exe "$Lean436" --timeout 1800 --state windows_parallel_v087_refl_state --receipt windows_parallel_v087_refl.json
    py -3 parallel_audit_refl_hotfix087.py receipt windows_parallel_v087_refl.json

If native fails, inspect the latest failed stage's stdout.txt and stderr.txt in the
state's attempts directory. Do not create a synthetic receipt. If successful, upload
the receipt. The existing Windows benchmark need not be repeated.

Local Python regression tests and static source comparisons are not native Lean
verification. Beta-delta confluence and Pi injectivity are pending native acceptance
only for the closed-value fragment; full raw confluence, full Pi injectivity,
Python implementation soundness and external meaning remain unproved or unverified.
