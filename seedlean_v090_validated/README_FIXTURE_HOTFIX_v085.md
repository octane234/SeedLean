# SeedLean v0.8.5 final fixture hotfix

Windows native audit of the first hotfix reached stage 44/44. Its last
fixture failed because the application of delta_subject_reduction passed
(by decide) where a WellFormedCtx proof was needed, and subsequently
passed a typing proof where a lookup equality was required. The correct
core theorem and the rest of its 202-name axiom inventory had already
passed the core stage. The full receipt was properly not issued.

This additive correction supplies explicit local he, hg, hl, ht proofs,
with the identity environment fixed before decide elaborates. It changes
only the last fixture in InversionBatch008; the 43 preceding stage
sources, compiled-core input, theorem statements, expected audit markers,
counts and all earlier files are unchanged. The first hotfix source is
preserved. The new native audit engine is the original unmodified engine,
with the additive plan adapter and migration logic.

## Resume without recompiling the core

After extraction to seedlean_v085_fixture_hotfix, run:

    py -3 verify_release_v085_fixture_hotfix.py
    py -3 inversion_audit_fixture_hotfix085.py check

    py -3 inversion_audit_fixture_hotfix085.py migrate --from-state "$HOME\Projects\seedlean_v085_hotfix\windows_inversion_v085_hotfix_state" --state windows_inversion_v085_fixture_hotfix_state

The migration demands the exact first-hotfix plan and verifies the
compiled-core digest, source and successful stage records (including
logs, markers and axiom audits) for all 43 previous stages, then copies
them to a new directory intact. It also preserves the failed-attempt
logs and rejects missing, changed or inconsistent checkpoints. It changes
only the plan identity and last source in the new state. The old state
is untouched apart from a temporary exclusive migration lock that is
removed. The local Lean process will revalidate every saved checkpoint
and execute only the last stage.

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    py -3 inversion_audit_fixture_hotfix085.py native --lean-exe "$Lean436" --timeout 1800 --state windows_inversion_v085_fixture_hotfix_state --receipt windows_inversion_v085_fixture_hotfix.json

    py -3 inversion_audit_fixture_hotfix085.py receipt windows_inversion_v085_fixture_hotfix.json

If the source state is missing or inconsistent, do not bypass migration
checks: run native against a genuinely fresh state directory to recompile
all stages. No benchmark rerun is necessary. The repaired final fixture
has not been compiled in the packaging environment; final native
acceptance remains pending. The original native audit is still REJECT,
despite its 43 successful checkpoints. Pi injectivity, general raw
subject reduction, Python implementation soundness and external meaning
remain unproven/unverified.
