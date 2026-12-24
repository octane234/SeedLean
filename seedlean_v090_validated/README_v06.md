# SeedLean v0.6.0: Restricted Lean Interoperability

## Status and scope

Implemented: a strict Lean Expr/NDJSON 3.1.0 subset adapter, generated explicit Lean source with a raw-expression audit, compact replayable transport receipts, and a separately implemented Python normalization-by-evaluation (NbE) reference checker. The original SeedLean kernel and all inherited files remain unchanged.

**Native Lean verification is UNVERIFIED in this release.** No Lean executable was available in the build environment; installing one was blocked by network/DNS access. The native runner correctly returned ABSTAIN (2). `Bridge.lean` and `LeanOnly.lean` are supplied for local Lean execution, but their native execution has not been tested here. The independently implemented Python oracle is not the official Lean kernel. There is no claim of general Lean or Mathlib compatibility, or a proof of kernel soundness.

## Quick start (PowerShell, Python 3.10+ and optional installed Lean 4)

```powershell
cd "$HOME\Projects\seedlean_v06"
py -3 verify_release_v06.py
py -3 -m unittest -v
py -3 seedlean_interop.py export arithmetic.sld -o arithmetic_v06_bundle
py -3 seedlean_interop.py verify arithmetic.sld arithmetic_v06_bundle --oracle
py -3 seedlean_interop.py import arithmetic_v06_bundle\bridge.ndjson --assume-nat-profile -o arithmetic_roundtrip.sld
Get-FileHash arithmetic.sld, arithmetic_roundtrip.sld
py -3 seedlean_interop.py verify arithmetic.sld arithmetic_v06_bundle --oracle --lean | Tee-Object windows_lean_v06.txt
lean LeanOnly.lean
py -3 replay_interop.py | Tee-Object windows_interop_replay.json
py -3 benchmark_interop.py | Tee-Object windows_interop_benchmark.json
```

The output directory must not exist before export. Choose a new name if repeating. Existing original files need not be modified. `--lean-exe` can select a trusted installed executable; `--timeout` limits each native process (default 120 seconds each for version and check). The elan-selected toolchain depends on current directory; use `lean --version` first. The version and source hash are recorded in the native runner result. Do not treat `receipt.slt` as evidence that Lean ran. Native verification can fail due to version/API differences or additional elaboration transformations; exact audit intentionally fails closed rather than relaxing the contract. No native proof or assumption is silently substituted. A custom executable is trusted to be genuine Lean, not a security sandbox.

Expected Python-side results: 339 tests (290 inherited, 49 new); 45 declarations and 31 theorems for arithmetic; 21,596 inherited kernel accounting units; 27,235 independent oracle units (not comparable to kernel units). The two arithmetic SLD SHA-256 values should be identical:

`1f5cc22cd61467bdb1697c602e419fe9a5ac764c2b357ac15a11e4a47aafa541`

## Research audit and translation contract

Primary sources consulted 2026-12-08:
- Lean.Expr API: https://lean-lang.org/doc/api/Lean/Expr.html
- Lean 4 export format 3.1.0 and external kernels: https://lean-lang.org/doc/reference/latest/External-Kernels/
- Exporter format spec: https://github.com/leanprover/lean4export/blob/master/format_ndjson.md
- Universe rules: https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/
- Nat recursor: https://lean-lang.org/theorem_proving_in_lean4/Inductive-Types/
- Lean command API: https://lean-lang.org/doc/api/Lean/Elab/Command.html

Lean Expr uses bound-variable indices, sorts, universe-instantiated constants, applications, lambdas and dependent function types. The documented NDJSON uses distinct name/level/expression tables with prior references. The bridge implements a restricted subset of these records. Its synthetic NDJSON header explicitly identifies SeedLean as the exporter and native Lean version/githash as UNVERIFIED. It is not a complete native Lean export; in particular it omits Nat's inductive declarations. An actual unfiltered lean4export output may contain unsupported records and is rejected, even if they are unused. No native exporter invocation was tested. The manually constructed native-format fixture is a specification-based test, not a captured Lean export.

Supported terms: explicit bvar, sort at fixed successor levels 0..32, closed monomorphic constants, app, lam, forallE. Explicit binder annotations only. Safe nonmutual definitions and theorems with proof bodies. Definitions may have regular/abbrev hints, which are not preserved as semantic metadata. Names in external import are restricted ASCII hierarchical components; synthetic export uses an injective namespace/hex encoding `SeedLean06.d_<ascii hex>` to prevent clashes with native constants. Import checks name collisions and prior constant availability. Native binder names and source metadata are ignored by the generated Lean audit, while raw import rejects metadata records. Exact statement/proof-body comparison is stronger than relying on equal pretty-printed text or a matching theorem name. It deliberately rejects structurally different but definitionally equivalent representations.

Nat: the bridge maps the fixed SeedLean Nat, zero, succ and Nat.rec.u to Lean Nat, Nat.zero, Nat.succ and Nat.rec.{u}. Importing references to these fixed primitives requires `--assume-nat-profile`; arbitrary inductive records are not accepted as evidence for the built-in profile. SeedLean's Church/Leibniz False, And, Or and Eq are translated as their own explicit definitions in the private name namespace, NOT to Lean's native inductive propositions or equality. No equivalence to those native constructs is asserted. The trusted local Lean installation provides its Nat profile during native verification; the profile is not independently audited for a malicious executable.

Unsupported: general universe polymorphism, symbolic max/imax/param levels, cumulativity changes, implicit binders, free/meta variables, let/proj/literals/metadata records, native Eq/And and arbitrary imported constants, axiom/opaque/quot/inductive records, unsafe/partial/mutual definitions, arbitrary recursion, general Lean syntax and .olean loading. A Lean proof that needs proof irrelevance or eta conversion can be rejected by SeedLean; this is a one-way restriction, not an inconsistency. `LeanOnly.lean` is a native-positive control pending execution. Its analogous SeedLean term is rejected by both Python checking algorithms: `k : F h` cannot be used as `F g` solely from two proofs h,g : P. Lean's proof irrelevance is expected to identify them.

## Verification layers

- `prepare`: bounded DAG decoding, original kernel admission, generate NDJSON, parse it using the strict adapter, re-admit every declaration, compare complete environment, exact SLD bytes and all statement fingerprints. Produce explicit Lean source and exact raw-expression checks.
- `verify --oracle`: reconstruct artifacts, check receipt payload and run independent Python NbE checker. This second algorithm evaluates with closures and quotes normal forms using de Bruijn levels, rather than using inherited shift/substitution/inference. A separate v0.3 reference DAG decoder is used by deterministic replay. Oracle is a bounded fixture reference, not hardened general Lean checking or formal soundness assurance.
- `verify --lean`: invokes trusted installed Lean on regenerated source in a temporary directory, requiring exit zero and final audit marker. Generated script compares actual admitted declaration kind, universe parameters, statement and proof value against raw expected expression constructors, up to binder names and source metadata. Any mismatch fails. Native verification status is emitted separately; serialized provenance does not grant authority. The Lean audit script itself has not been executed in this build environment.
- Compact `SLT06` receipt: zlib compressed canonical JSON commits to input DAG, synthetic NDJSON, Lean source, kernel and adapter code, statement fingerprints, explicit forward/backward mapping contract and external obligations. No arbitrary receipt can bypass replay. Bounded decompression rejects expansion/trailing data. Payload equality, rather than compressed-byte equality, permits different zlib encoders. Human intended meaning is always UNVERIFIED.

## Resource accounting and limits

Default caps: 8 MiB input/output, 64 KiB per NDJSON line, 50,000 entries per index table, 2,048 declarations, 200,000 aggregate expanded term occurrences, depth 80, fixed universe levels <=32, 500,000 inherited work units per declaration, 10,000,000 aggregate inherited units (checked after each declaration). The bridge and oracle still retain in-memory environments; limits are not hard OS memory or CPU ceilings. Original DAG decoder and Python runtime allocate their own metadata and temporaries. The runner captures native process output in memory. Resource exhaustion yields ABSTAIN where classified; unsupported/malformed/incompatible input yields REJECT; missing Lean yields ABSTAIN. Inherited `Reject` exceptions for some size limits may still be classified as REJECT. No output certificate is committed on rejected NDJSON import. Output bundle creation is best-effort transactional, not crash-atomic.

`interop_benchmark.json`: five workloads, three warm timing and separate tracemalloc trials, fresh child process high-water one trial. Stages with prebuilt input exclude its resident allocations. Peak stages are not additive. Process high-water was already high before the measured stages; no reliable total RAM reduction is established. Native Lean performance and Windows performance are unmeasured. Synthetic repeated proofs are not Mathlib workloads.

`interop_replay_results.json`: exact hashes and fingerprints for demo, arithmetic, add_comm and all 31 extracted target certificates, independent reference decoder agreement and NbE work. Source-only clean replays are recorded in `interop_clean_replays.json`. The original 31 theorem fingerprints are unchanged. Negative tests include wrong proofs, fake/malformed records, name injection, self/forward references, binder info, native equality, proof irrelevance, expansion and depth, corrupted/forged provenance and missing native executable.

## Files

- `seedlean_interop.py`: adapter, native source generator, receipt and CLI.
- `reference_interop.py`: independent bounded NbE oracle.
- `test_interop.py`: 49 new tests.
- `benchmark_interop.py`, `interop_benchmark.json`: reproducible stage/resource benchmarks.
- `replay_interop.py`, `interop_replay_results.json`: deterministic replay.
- `LeanOnly.lean`: proof-irrelevance positive control for native Lean (execution pending).
- `verify_release_v06.py`, `frozen_v06.json`, `SHA256SUMS_v06.txt`: payload/frozen inheritance check. Optional argument: directory containing earlier ZIP files.

All v0.5.1 files are retained byte-for-byte; earlier versions remain separate archives. No SCT research E03 was executed.
