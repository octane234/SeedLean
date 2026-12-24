# SeedLean v0.6.1 — Direct Kernel Interoperability and Compression Algebra

This additive release freezes every file of v0.6, including all 339 inherited tests, and all eight previous ZIP hashes. It does not change the mathematical kernel, independent NbE checker, prior adapters or certificate format. No general Lean or Mathlib compatibility, complete semantic equivalence, or formal kernel soundness is claimed.

## Native verification boundary

`SeedLean06_RawArithmeticAudit_v2.lean` is the exact source the user confirmed passed on Windows Lean 4.36.0. Its SHA-256 is recorded in `windows_native_v06_attestation.json`. This is a user-reported result, not a newly captured machine log. `--layout raw` reproduces those bytes for the complete arithmetic certificate. `--layout shared` generates a new compact native audit, which has NOT been run in official Lean in this build environment. `direct_native_attempt.json` records the missing executable. Native wrapper success/failure transcript tests are simulated, not native execution.

Both layouts use the previously validated synchronous `Kernel.Environment.addDeclCore` pattern, passing only the returned checked kernel environment onward. No provisional `Lean.addDecl` admission, fallback axioms, or surface elaboration of the mathematical terms. Definitions use safe abbreviation hints, theorems are theorem declarations, and every admitted type and proof body is compared structurally with the corresponding expected core expression (binder names and metadata ignored, binder info/universes/constant names retained). A negative control must fail specifically with declaration type mismatch; a positive control must be admitted. Neither control's returned environment is used for mathematical declarations. In the shared layout, a dictionary of Lean.Expr descriptors is reconstructed in chunks of 64 using checked array lookups (no default on out-of-range); every declaration's roots refer to that dictionary. It shares syntax, not a proof of validity in all contexts.

The Python runner regenerates all artifacts from the supplied certificate, refuses modified source, verifies the selected scope, requires Lean version 4.36.0, successful process exit, absence of warnings/errors, the exact ordered control and declaration audit log, and the expected completion marker. A marker alone is insufficient. Timeout and recognized resource exhaustion abstain. Logs are spooled to temporary disk and bounded before reading, not capped at write time. The Lean executable and its installed toolchain must be trusted; a process receipt is not a signed remote attestation. The native audit checks the translated terms, not the correctness of arbitrary translation algorithms or human intentions. The separate `--oracle` path invokes the independent Python NbE checker and an independent parser of shared source data rows against the reference DAG decoder. The latter is not a Lean interpreter. Native shared-helper semantics and wrapper behavior remain pending real execution.

## Windows instructions

Extract into `$HOME\Projects\seedlean_v061`. Keep all older versions unchanged. Run in PowerShell:

```powershell
cd "$HOME\Projects\seedlean_v061"
py -3 verify_release_v061.py
py -3 -m unittest -v
lean --version
```

First reproduce the previously successful raw audit (new wrapper, old source):

```powershell
py -3 seedlean_direct.py export arithmetic.sld --layout raw -o arithmetic_raw_v061
Get-FileHash SeedLean06_RawArithmeticAudit_v2.lean, arithmetic_raw_v061\DirectAudit.lean
py -3 seedlean_direct.py verify arithmetic.sld arithmetic_raw_v061 --layout raw --oracle --lean --timeout 420 --native-receipt windows_raw_v061.json
```

Then verify a smaller shared-expression audit before the complete library:

```powershell
py -3 seedlean_direct.py export arithmetic.sld --target add_comm -o add_comm_v061
py -3 seedlean_direct.py verify arithmetic.sld add_comm_v061 --target add_comm --oracle --lean --timeout 420 --native-receipt windows_add_comm_v061.json
py -3 seedlean_direct.py export arithmetic.sld -o arithmetic_shared_v061
py -3 seedlean_direct.py verify arithmetic.sld arithmetic_shared_v061 --oracle --lean --timeout 420 --native-receipt windows_shared_v061.json
```

Use fresh bundle and receipt names; pre-existing output directories and native receipt paths are rejected. `--target` can be repeated. Omit `--lean` for Python-only verification, which reports native UNVERIFIED. `--max-source-bytes 100` deliberately causes ABSTAIN (exit 2). The same layout, targets and resource contract must be specified for export and verify. Native receipts store actual logs and digests only after success. The shared standalone `ArithmeticShared.lean` can also be inspected/run directly, but use the wrapper for strict transcript and correspondence checks. UTF-8 diagnostics are configured in the new CLI; old v0.6 is untouched.

## Reproducibility and limits

```powershell
py -3 replay_direct.py | Tee-Object windows_direct_replay.json
py -3 benchmark_direct.py | Tee-Object windows_direct_benchmark.json
py -3 benchmark_direct.py --fixture arithmetic --native --timeout 420 | Tee-Object windows_native_benchmark.json
```

`direct_benchmark.json` contains six workloads, three timing and memory trials per stage, plus one fresh child high-water trial per direct layout. No native timing was measured here. `direct_replay_results.json` covers eight scope/layout configurations and deterministic source/payload hashes; repeat source-only runs agreed. `direct_test_results.txt` records the full suite result. Native runtime/memory of the shared layout is unknown. Python tracemalloc excludes native allocations and does not measure total RSS. Process high-water was already elevated before the measured stage. The raw arithmetic source compresses better than shared source with generic gzip alone; the shared dictionary provides executable structure, not a universal byte compression win. The full preparation path validates the whole parent and re-admits the selected scope, so scoped native auditing does not imply scoped Python preparation work. No global streamed RAM bound: the translator retains a dictionary and environment. Fixed input/output, node, declaration, universe, depth, expansion and logical work limits plus native timeout; no hard OS memory or disk cap. Older NDJSON import remains restricted/synthetic; no new genuine Lean export support.

Exit codes: 0 success of requested checks, 1 rejection (malformed data, mismatch or native failure, not necessarily a refutation), 2 abstention. External meaning always UNVERIFIED. All prior files and release manifests are retained; `verify_release_v061.py` checks them, and optionally the prior ZIP archives in a supplied directory.
