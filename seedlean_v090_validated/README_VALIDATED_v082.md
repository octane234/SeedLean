# SeedLean v0.8.2 — Validated release

Native naturality specification: **ACCEPT, historical Windows native execution**.
The original v0.8.2 candidate is preserved unchanged, including its historical
PENDING status. This additive document and the pinned evidence verifier update
the status based on the supplied Windows receipt. All 280 original candidate
files (including its manifest, source, tests and predecessor receipts) are
byte-identical. No proof, implementation, example or original release file was
changed. The original validated v0.8.1 payload (259 files) remains frozen.

## Verification results

- 689 Python regression tests rerun: OK.
- 31 original theorem fingerprints replayed: match (2 exact-supported, 29 exact abstentions).
- 115 ordered native theorem/axiom audits, 907 examples (36 new theorems; 365 new examples).
- 8 axiom-free theorems in total, 2 new; zero sorryAx dependencies.
- All native diagnostics, markers, source and transcript digest checks passed.
- Windows Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
- Reported native elapsed time: 77.39521620003507 s.
- 16 additional evidence mutation controls rejected or abstained; separate from regression suite.
- Both Windows JSON files retained verbatim. Receipt checks are consistency
  checks of reported execution, not independent fresh native execution or a
  cryptographic attestation.

## Windows benchmark (three trials)

Sequential and fused medians for the checked syntax stages:

| Case | Seq ms | Fused ms | Seq traced peak B | Fused traced peak B |
|---|---:|---:|---:|---:|
| repeated_32 | 9.9444 | 5.0044 | 34534 | 5582 |
| repeated_256 | 140.2347 | 70.4956 | 407886 | 22438 |
| under_binder_64 | 30.2209 | 13.6436 | 185614 | 122590 |
| unused_32 | 3.1296 | 15.6998 | 1766 | 48726 |

The 256-occurrence case shows 94.50% lower peak traced Python allocations,
about 1.99x speedup, and unchanged canonical result digest and size (239104 B).
In contrast unused_32 exposes eager composition overhead. All 48 deterministic
leaf fields (12 per workload) were regenerated and matched frozen local results;
all reported trial medians and process memory consistency were checked.
Windows timing/allocations/RSS were not independently remeasured. Peak traced
allocation is not total process RSS. No universal superiority or hard memory
bound is asserted.

## PowerShell

Extract in a new directory, not over candidate v0.8.2. Then:

```powershell
cd "$HOME\Projects\seedlean_v082_validated"
py -3 verify_release_v082_validated.py
py -3 verify_windows_evidence_v082.py
```

Expected: release integrity PASS, historical_native_naturality_specification
ACCEPT and receipt_consistency ACCEPT; benchmark_consistency ACCEPT.
Optional reruns:

```powershell
py -3 -m unittest discover -v
py -3 audit_windows_evidence_controls_v082.py
```

The prior candidate `verify_release_v082.py` and `naturality_audit.py check`
continue checking the original candidate contract (and its original pending
native status); use the new validated verifier for this augmented release.
Do not replace the frozen archived receipts. For fresh native execution use
a **new** receipt name:

```powershell
$env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
$Lean436 = (elan which lean).Trim()
py -3 naturality_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_naturality_v082_fresh.json
```

## Soundness boundaries retained

General dependent typed substitution, head-context weakening, dependent
binder transport, and Python implementation soundness are not established by
this release. The checked algebra establishes syntactic substitution and
renaming laws, application naturality and the explicitly restricted typed
transport theorems in the generated Lean source. The independent runtime
checks and finite regression results are not a universal refinement proof.
External meaning remains UNVERIFIED.
