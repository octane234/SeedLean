# SeedLean v0.8.4 — Validated Typed Conversion and Subject Reduction

Historical Windows native verification: ACCEPT. This release preserves
all 375 native-hotfix files verbatim, including all 365 original candidate
files and their earlier immutable lineage. The candidate and hotfix
records retain their original pending status; this additive record and
the new verifier establish the current reported native status.

## Evidence

- 793 regression tests rerun: OK (781 original candidate tests plus 12
  hotfix controls).
- All 31 theorem fingerprints replayed, identical frozen replay JSON
  (2 exact-supported closures, 29 exact abstentions).
- Windows Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
- All 36 native stages accepted; 35 unchanged checkpoint sources plus
  the explicitly corrected final fixture; 175 total theorem audits
  (25 new), 1606 formal examples (175 new).
- 10 axiom-free theorems (1 new: raw_step_conversion); 0 sorryAx
  dependencies. The remaining audited theorems use approved axioms only.
- Reported successful-stage elapsed sum: 328.338417399209 seconds.
  This excludes the original failed attempt and non-stage overhead.
- 19 adversarial receipt mutations rejected/abstained, separately from
  regression tests.
- Corrected source SHA-256:
  d3573c4eb60ed2237c0477f6ea53deeb8ebb1f2c277d3b248fed535d8531ce30.
- The actual submitted Windows receipt is retained verbatim and its
  source, stage, transcript, axiom, and reported module bindings checked.
  Native execution was not repeated here. Such receipts are consistency
  evidence, not cryptographic attestation.

## Mathematical scope

The locally justified TypedStep derives both endpoint typings and raw
conversion at one type in a checked environment. The formalized beta/delta
steps support all six compound positions and head-context transport upon
binder-domain conversion. Dependent argument and lambda-domain rules
require explicit formation premises. TypedChain composes these certified
steps. The raw directional relation also includes iota, but completeness
of typed certificates for raw steps and unrestricted raw subject
reduction are NOT established. Neither is general typing inversion,
regularity, confluence, normalization, unrestricted dependent type theory,
or Python implementation soundness. External meaning is unverified.
All previous validated soundness boundaries remain unchanged.

## Benchmark status

The archived local benchmark's deterministic fields were independently
regenerated and trial medians checked. The 48-step trace replay reported
147105 versus 279033 traced peak bytes for streaming versus retaining the
trace, about 47.3% lower traced allocation; reported median times were
33.93 versus 27.03 ms. These are workload-specific local syntax-stage
measurements, not native Lean metrics, RSS bounds or universal speedups.
No Windows benchmark file was supplied for this release. The local
benchmark consistency is ACCEPT; Windows benchmark status NOT_SUPPLIED.

## PowerShell

Extract in a fresh directory. Then:

    cd "$HOME\Projects\seedlean_v084_validated"
    py -3 verify_release_v084_validated.py
    py -3 verify_windows_evidence_v084.py

Expected: integrity PASS, historical_native_reduction_specification
ACCEPT, restricted_subject_reduction ACCEPT_LOCALLY_JUSTIFIED,
receipt_consistency ACCEPT, local benchmark_consistency ACCEPT,
windows_benchmark_status NOT_SUPPLIED.

Optional:

    py -3 -m unittest discover
    py -3 audit_windows_evidence_controls_v084.py

No additional Lean execution is necessary to check the archived receipt.
For fresh native execution, use the additive hotfix audit runner with
fresh state and receipt names, not the original failed candidate runner.
