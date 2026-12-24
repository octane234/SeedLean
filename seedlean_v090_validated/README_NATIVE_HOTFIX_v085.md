# SeedLean v0.8.5 native elaboration hotfix

The original v0.8.5 archive remains intact. The first Windows core
compilation reported indexed constructor case-pattern errors in
head_has_type. The generated diagnostics showed a Constant supplied where
Ctx was expected and unknown identifiers for later case-pattern arguments.
The two affected audits were head_has_type and generation_reconstruct
(the latter depends on the former); both reported sorryAx. All other 25
new theorem reports shown in the screenshot contained only permitted
axioms. The original entire native run was correctly REJECTED. No receipt
exists, and no native acceptance is inferred from an individual report.

The patch removes explicit constructor-field binding names from three
case alternatives (sort, var, cn) and lets Lean infer their parameters
from the goal and lookup hypothesis. The other case branches and every
theorem statement remain unchanged. The original files are retained, and
the corrected sources are separate files. The corrected audit plan changes
only BinderCore source and combined source hashes; 43 later stage sources
and expected markers are identical. No old checkpoints may be imported:
the failed core has not been verified and the compiled module changes.

Native Lean is not installed in the packaging environment. The patch is a
candidate until native elaboration and all 44 stages succeed. The old
audit engine is reused unmodified, including its zero-sorryAx and
diagnostics rejection policy.

## PowerShell

Extract this archive to the new seedlean_v085_hotfix directory.

    py -3 verify_release_v085_hotfix.py
    py -3 inversion_audit_hotfix085.py check

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    & $Lean436 --version
    py -3 inversion_audit_hotfix085.py native --lean-exe "$Lean436" --timeout 1800 --state windows_inversion_v085_hotfix_state --receipt windows_inversion_v085_hotfix.json

Use the identical command to resume after an ABSTAIN caused by timeout.
Do not reuse the failed state directory. After native acceptance:

    py -3 inversion_audit_hotfix085.py receipt windows_inversion_v085_hotfix.json

The supplied Windows benchmark from the original candidate has already
been independently checked for deterministic consistency; no executable
benchmark code changed. Its timing/allocations were not remeasured or
attested independently. No need to rerun it.

    py -3 verify_inversion_benchmark085.py windows_inversion_benchmark_v085.json

Python soundness, Pi injectivity, general raw subject reduction and
external meaning remain unproven/unverified. If successful, send the new
hotfix receipt. If rejected, send the diagnostic (preferably the full
stdout.txt and stderr.txt of the failing stage).
