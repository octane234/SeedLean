# SeedLean v0.8.3 — Native audit hotfix 1 (candidate)

The original v0.8.3 candidate archive and all 316 original files remain unchanged.
This package adds a proof correction, a partitioned native audit, evidence checks,
and 14 regression controls. It is NOT a validated native release.

## Root cause

The Windows proof-only probe reached an error at BinderProofProbe.lean:3339:4.
The zero case of typedSub_head requires HasType e g x (subst x 0 (lift (0 + 1) 0 a)).
The previous simplification failed to normalize the lift amount before applying
subst_lift_cancel. The correction explicitly changes the goal to the
definitionally equal HasType e g x (psub (headImage x) (lift 1 0 a)),
then rewrites by psub_head and subst_lift_cancel and uses hx.

No theorem statement changes. The original failing probe shows sorryAx in
typedSub_head, head_substitution, and typed_root_beta. The other reports,
including psub_typing, do not contain sorryAx. This is diagnostic evidence
only; the corrected source has not been executed under Lean on this host.

## Windows PowerShell (from the new extracted directory)

    py -3 verify_release_v083_hotfix.py
    py -3 -m unittest discover
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    & $Lean436 --version
    py -3 binder_audit_hotfix.py native --lean-exe "$Lean436" --timeout 420 --state windows_binder_v083_state --receipt windows_binder_v083_hotfix.json

If ABSTAIN due to timeout, repeat the identical native command. Each invocation
uses a separate limit of 420 seconds; the completed stages remain on disk.
No timeout is an acceptance. If REJECT, stop and preserve the diagnostic
stdout.txt/stderr.txt under windows_binder_v083_state/attempts. If the same
stage repeatedly times out, preserve its partial logs; do not blindly retry.
A stale running.lock can only be removed after ensuring no audit process is
running. A mismatched state must not be reused; retain it and choose a fresh
state directory. Successful audit receipts cannot be overwritten by this runner.

Once native succeeds:

    py -3 binder_audit_hotfix.py receipt windows_binder_v083_hotfix.json

Return the actual JSON receipt. The check subcommand only checks the plan, not Lean.
The original binder_audit.py has deliberately not been edited; it still
uses the original candidate proof and is not the corrected audit entry point.

## Audit architecture

The corrected core combines the exact validated v0.8.2 source (907 examples,
115 audited theorems) and 35 binder candidates. Lean must compile it to
BinderCore.olean with zero warnings/errors, ordered audit reports, permitted
axioms only, and no sorryAx. The 524 original new examples are partitioned
at complete fixture group boundaries, preserved in order and byte-for-byte.
Every batch imports that core, asserts the original examples and emits
group and batch markers. All 25 stages are mandatory. Stages bind the source,
compiled core hash, version and logs; incomplete checkpoints cannot yield a
full receipt. Lean kernel checking remains enabled. The compiled module and
source plan are checked on resume. Subprocess timeouts use the remaining
launch budget; small OS cleanup and Python verification overhead is possible.
No guarantee is made that each stage will finish on every machine.

This is a newly written audit runner tested by Python controls, not run with
Lean on this host: module compilation/import behavior and corrected theorem
still require Windows native execution. The local receipt is not a signed
attestation; transcript checks cannot prove that a reported execution occurred.
A successful full receipt would establish the stated declarative typed
substitution theorem in the frozen calculus, not unrestricted dependent
type theory, Python implementation soundness, external semantics, or a hard
process memory bound.

## Benchmark

The uploaded Windows benchmark and failed probe are included byte-identically.
Run py -3 verify_binder_evidence_hotfix083.py to independently regenerate
deterministic workload outputs and verify trial medians and reported RSS
consistency against the original local benchmark. No new Windows timing
measurement or native benchmark is claimed.

The 24-binder direct extension and iterated extension produce the same
4,702-byte image table. Reported Windows medians: 3.3186 ms direct versus
79.0998 ms iterated; 18,390 versus 38,262 traced peak allocated bytes.
Work: 1,616 versus 38,760. This is a syntax-path workload, not a typing proof
or a general performance guarantee.
