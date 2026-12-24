# SeedLean v0.8.9 — Lift-gap proof hotfix (native pending)

The original Windows run rejected SubjectCore because of two unsolved
induction goals in lift_gap (pi and lam). The displayed goals contained
lift 1 (d + c + 1) (lift d (c + 1) b) whereas the induction hypothesis
uses d + (c + 1). The later sorryAx dependencies are downstream; the original
run is rejected and does not produce a valid receipt.

The only proof edits are the two binder branches:
    simp only [lift]
    rw [ia c, Nat.add_assoc d c 1, ib (c + 1)]
A pretty-printer width setting (240) precedes the existing axiom audits so
long axiom lists do not wrap. No parser/gate relaxation. No theorem statements,
definitions, hypotheses, fixture sources, kernel rules or expected audit
records have changed. No axioms or admits added. All 610 original v0.8.9 archive
members are retained byte-identically. The original 924-test regression
report remains historical; all 12 v0.8.9 tests and 6 focused hotfix tests
were rerun successfully.

Native Lean is unavailable here, so this repaired candidate is NOT validated.
The prior failed state is intentionally not reused. SubjectCore must pass on
the same previously validated v0.8.8 BinderCore.olean, then all eight fixture
stages must pass. Receipt rejection on warnings/errors, nonzero exit,
sorryAx, unexpected axioms and malformed/missing logs is unchanged.

## PowerShell
    py -3 verify_release_v089_lift_hotfix.py
    py -3 subject_audit_lift_hotfix089.py check
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    $Prior = "$HOME\Projects\seedlean_v088_namespace_hotfix\windows_iota_v088_namespace_state"
    py -3 subject_audit_lift_hotfix089.py native --lean-exe "$Lean436" --prior-state "$Prior" --timeout 7200 --state windows_subject_v089_lift_state --receipt windows_subject_v089_lift.json

Resume using the same repaired command on timeout. If it succeeds, run:
    py -3 subject_audit_lift_hotfix089.py receipt windows_subject_v089_lift.json

If SubjectCore or a fixture fails, send the first actual diagnostics.
Do not try to validate a missing receipt. The original Windows benchmark
(if produced) remains applicable to the unchanged primitive executable
checker; it can be uploaded separately. No need to redo it for this
proof-only hotfix.

Expected cumulative totals after successful native receipt: 352 theorem
audits (324 historical, 28 new), 2223 examples (2143 historical, 80 new).
Subject reduction remains conditional on checked environments and well-formed
contexts. General Python implementation soundness and normalization are
unproven; external meaning unverified.
