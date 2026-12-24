# SeedLean v0.8.7 — Native closure-bridge hotfix 1
The original Windows native run REJECTED, so no successful v0.8.7 receipt
was available. The screenshot shows bd_reduces_raw and bd_reduces_conv
depending on sorryAx, and downstream bridges inherit it. It also shows
bd_confluent and checked_bd_confluent audited with propext and Quot.sound,
without sorryAx. That is encouraging, but the cumulative run is rejected.
The exact Lean error lines were not supplied. This is a targeted candidate
repair, not a verified diagnosis of the elaborator or an accepted release.

The two bridge proof bodies now expose the Steps closure explicitly and
use constructor-based induction without positional names of indexed
constructor cases. No theorem statements, calculus rules, or axiom
allowlists change. No sorry or admits are introduced. The 500 original
candidate files are preserved byte-for-byte. The plan retains all 289
target audits, 1968 formal examples, 60 stages. Only BinderCore changes;
59 other stage sources remain identical. Because the core changes,
use a new native checkpoint directory and receipt filename, not the
original failed v0.8.7 state.

The uploaded Windows benchmark's deterministic fields and reported medians
pass independent consistency verification, and the original benchmark
is included. It is not evidence of a successful native Lean audit.

## Windows PowerShell
Extract to seedlean_v087_hotfix; keep seedlean_v087 intact.

    py -3 verify_release_v087_hotfix.py
    py -3 parallel_audit_hotfix087.py check
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()

Run the proof-only probe first, bound to the validated v0.8.6 core:
    py -3 parallel_audit_hotfix087.py probe --lean-exe "$Lean436" --timeout 1800 --prior-state "$HOME\Projects\seedlean_v086\windows_rigidity_v086_state" 2>&1 | Tee-Object -FilePath parallel_hotfix_probe.txt

On a probe error, upload the full parallel_hotfix_probe.txt so exact
diagnostics are available. If the v0.8.6 core is missing or has a different
digest, skip the probe and use the full native invocation instead.
Only after the probe passes (or if it was unavailable):
    py -3 parallel_audit_hotfix087.py native --lean-exe "$Lean436" --timeout 1800 --state windows_parallel_v087_hotfix_state --receipt windows_parallel_v087_hotfix.json
    py -3 parallel_audit_hotfix087.py receipt windows_parallel_v087_hotfix.json

Upload the successful hotfix receipt. If native fails, keep the error log.
The hotfix does not extend confluence to iota or claim Python soundness.
The 0.8.8 iota extension waits for this acceptance.
