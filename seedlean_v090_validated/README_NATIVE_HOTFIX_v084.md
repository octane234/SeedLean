# SeedLean v0.8.4 — Native fixture hotfix 1

The reported Windows audit passed BinderCore and batches 1–35 of the
36-stage plan. The final ReductionBatch011 ran all group markers but
reported an elaboration error in the checked-global-delta fixture:
"Expected type must not contain metavariables", because the declaration
argument to checked_delta_endpoints was an underscore in a by-decide goal.
The reported run is not a completed native receipt.

The corrected fixture explicitly supplies the environment and declaration
to checked_delta_endpoints. This changes one proof line, no statement,
kernel, new theorem candidate or any earlier fixture. All 365 original
candidate files are included verbatim. The 35 earlier stage sources,
counts, and expected audit lists are identical. New combined source:
885919 bytes, SHA-256
d3573c4eb60ed2237c0477f6ea53deeb8ebb1f2c277d3b248fed535d8531ce30.

## Reuse actual successful checkpoints

Extract as a fresh project sibling of seedlean_v084. Do not overwrite or
delete the original state. In Windows PowerShell:

    cd "$HOME\Projects\seedlean_v084_hotfix"
    py -3 verify_release_v084_hotfix.py
    py -3 reduction_audit_hotfix084.py migrate --from-state "$HOME\Projects\seedlean_v084\windows_reduction_v084_state" --state windows_reduction_v084_hotfix_state

Migration refuses locked states, any missing/altered completed checkpoint,
unexpected previous plan, compiled module digest drift, invalid logs,
altered final source, an existing final checkpoint or existing destination.
It verifies all 35 actual successful transcripts against the original plan
and copies the state (including failed attempt diagnostics) into a new
directory. Only the unaccepted final stage source and the new identity
plan change in the copy. The copied compiled core and prior checkpoints
remain byte-identical. The operation temporarily locks the original state
and then releases the lock; the original file bytes are preserved.
There is no fabricated checkpoint, new native execution, or receipt on
migration. The synthetic unit tests exercise this protocol only in
temporary directories; they are not native evidence.

Then:

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    py -3 reduction_audit_hotfix084.py native --lean-exe "$Lean436" --timeout 1800 --state windows_reduction_v084_hotfix_state --receipt windows_reduction_v084_hotfix.json

The unchanged native runner re-verifies migrated checkpoints and compiles
only ReductionBatch011, then checks every report. If ABSTAIN, repeat the
same native command; if REJECT, retain the attempt logs and stop. When
complete, upload windows_reduction_v084_hotfix.json along with the
Windows benchmark from the original candidate directory, if present.

Optional:

    py -3 reduction_audit_hotfix084.py receipt windows_reduction_v084_hotfix.json

A fresh full audit is also supported without migration, using a separate
empty state and new receipt name. The new proof line and migration have
not been exercised with actual Windows Lean here; the final native
receipt and complete specification acceptance are pending. Subject
reduction remains restricted to locally justified typed reduction,
not arbitrary raw reduction. Python implementation soundness remains
UNPROVEN and external meaning UNVERIFIED. Stage logs and receipts are
reported execution evidence, not cryptographic attestations.
