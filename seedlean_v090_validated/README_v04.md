# SeedLean v0.4.0: Memory-Bounded Verification

SeedLean is a small Lean-inspired dependent-type proof checker, not Lean or a compatible substitute. v0.4 retains the exact v0.2 kernel and v0.3 DAG implementation, and all 102 inherited tests. This release adds a two-pass framed streaming verifier with explicit cache and input limits. 145 tests passed on Linux/Python 3.13.5; Windows validation is pending. The kernel is not formally proved sound.

## Quick start (Python standard library only)

Extract alongside the earlier versions, then in Windows PowerShell:

```powershell
cd "$HOME\Projects\seedlean_v04"
py -3 seedlean_stream.py --version
py -3 -m unittest -v
py -3 seedlean_stream.py check arithmetic.sls --env-entries 32
py -3 seedlean_stream.py check arithmetic.sls --env-entries 0 --infer-entries 0
py -3 seedlean_stream.py check add_comm.sls --env-entries 4 --expect add_comm=21f912feb3d5b61743d337b48bc5eb68c070be262a868ed3a33edac513bdb67b
py -3 seedlean_stream.py inspect arithmetic.sls
py -3 seedlean_stream.py pack arithmetic.sld add_comm -o compact.sls
py -3 seedlean_stream.py check arithmetic.sls --steps 1
$LASTEXITCODE
```

Full arithmetic: 45 declarations, 31 theorems, zero declared axioms, 21,596 logical work units. Extracted add_comm: 9 declarations, 7 theorems, 7,772 work units. Exhaustion exits 2 (`ABSTAIN`); rejection exits 1; acceptance exits 0. The old `seedlean.py` and `seedlean_dag.py` commands are unchanged. `inspect` is structural only, never proof verification. `pack` converts text or .sld, using the existing full-memory checker and closure extraction; the writer verifies the generated .sls before publishing it atomically. It is not a bounded-memory converter. Use the existing .sld format when minimizing disk space is paramount.

## Design and trust boundary

SLS v1 framing: 36-byte magic/profile header, big-endian u32 declaration count, then a u32 byte length and a complete canonical single-declaration SLD frame for each declaration. A SHA-256 checksum over all preceding bytes terminates the file. Each frame also carries the v0.3 checksum. The outer digest is integrity checking, not authentication or proof validity. Repeated nodes share within frames but not across frames. The snapshot is a private temporary file and uses disk space roughly equal to the stream size (the OS may cache it).

Preflight reads one frame at a time, validates wire structure, scans type and value references, rejects duplicates and non-earlier dependencies, and copies bytes to the snapshot. It records bounded frame metadata, SHA-256 addresses, and the dependency graph. It checks the outer checksum and EOF before mathematical verification. Admission then rereads each frame, checks its hash and structure, and calls the unchanged mathematical kernel. Only checked declarations enter the logical environment. The active cache is a bounded LRU; `live` additionally releases declarations at conservative last use. Misses reconstruct previously admitted declarations from the private snapshot, without re-running their proofs. No future or rejected declaration may be resolved. The logical environment's domain is monotone even when its in-memory representation is not. An unexpected reload is still safe, rather than a reason to trust a missing proof.

Let each declaration i depend directly on earlier declarations D(i), including constants in both its type and value. Set L(i)=i, and traverse i backwards, updating L(j)=max(L(j),L(i)) for j in D(i). The result is the maximum index of a declaration whose transitive closure contains j (including j itself). This follows by reverse topological induction: all successors of j have already received the maxima of their successors. An exact independent traversal of each ancestor closure checks the implementation. The intervals [j,L(j)] are a conservative static liveness schedule. They can overestimate dynamically needed evidence, since not all syntactic references are unfolded. The safety argument is stronger than liveness: eviction preserves the logical mapping because a miss restores the same admitted declaration bytes. This is a design argument, not a mechanized soundness proof.

Optional inference cache (`--infer-entries` > 0): exact structural term and complete binder context as key; success only, scoped to a single immutable admission environment. It clears at each admission boundary. Cache hits charge the logical work of the original inference, so a memoized check cannot use less logical budget merely because a result was cached. The reported `saved_infer_work` is work avoided inside inference but still charged, not wall time. The default is disabled because measured overhead outweighed its benefit. No normalization rule was changed, and no term-only memoization of open terms is used.

## Explicit resource contracts

Run `py -3 seedlean_stream.py check --help` for all bounds. Defaults: stream 64 MiB, frame 8 MiB (also subject to v0.3 limits), 10,000 declarations, 250,000 dependency edges, 2,000,000 expanded term occurrences across the stream, 500,000 logical work units/declaration, 100,000,000 total logical work units, 32 cached declarations, 100,000 expanded occurrences in the declaration cache, 0 inference entries (disabled), 100,000 inference-cache expanded occurrences, 1,000,000 checked-frame reloads. Limits are checked on admission, structural scan or cache insertion. Zero declaration-cache entries is supported. `--policy lru` omits last-use eviction; both policies share identical mathematical rules. An oversize cache item is used transiently but not retained in the cache.

These are exact cardinality/work bounds, not hard physical memory, wall-clock or disk quota guarantees. Plan metadata and the optional fingerprint map grow with declarations/edges. One frame, current declaration, Python objects held by the kernel call stack, generated normalization terms, error formatting, hashing and output construction are outside cache bounds. Normalization uses the inherited logical budget, not a hard allocation cap. Fingerprint generation is outside logical work accounting and can reconstruct multiple dependencies; `--no-fingerprints` disables reporting (cannot be combined with a pin). Filesystem errors/malformed wire are rejected; explicit resource limit, recursion or MemoryError at CLI boundary abstain. A process killed by the OS cannot print a graceful status. No partial acceptance is printed on failure. Do not treat arbitrary hostile Python code in the same process as an untrusted input boundary. No independent mathematical kernel or formal proof of soundness yet.

## Reproducibility and benchmarks

```powershell
py -3 replay_stream.py
py -3 benchmark_stream.py --group library | Tee-Object windows_library_v04.json
py -3 benchmark_stream.py --group scale --max-scale 512 --quick --repeats 1 --memory-repeats 1 | Tee-Object windows_scaling_v04.json
py -3 graph_tradeoffs.py | Tee-Object windows_graph_v04.json
```

Library timing: three warm trials; traced memory: two trials. Scaling: one trial each, exploratory; 128 and 512 declarations. The larger initial run timed out, so the completed quick scaling run is retained instead; 2048 is available in the script but not measured in this release. One child-process peak sample per mode; Linux VmHWM rechecked separately (`process_recheck.py`), Windows PeakWorkingSetSize. Original ru_maxrss readings retained in JSON. Process high-water marks include Python imports/runtime and environment overhead. Do not subtract separate stage peaks as if they were simultaneous or additive. Timed checks omit fingerprints equally; v0.3 returns a full environment whereas v0.4 returns a summary; retained-allocation numbers therefore have different output semantics. Preflight includes decoding/metadata and disk snapshot; check-with-prebuilt-plan excludes plan/snapshot allocation, but includes current-frame decode, cache and normalization; v0.3 historical kernel-only excludes prebuilt input terms. Exact cache counts are not bytes. No isolated normalization-only physical peak was measured.

| Library | SLD bytes | SLS bytes | v0.3 DAG traced peak B | v0.4 stream traced peak B | DAG ms | stream ms |
|---|---:|---:|---:|---:|---:|---:|
| demo | 946 | 2335 | 75451 | 41300 | 1.836 | 5.606 |
| arithmetic | 3157 | 7356 | 242872 | 78928 | 8.937 | 19.457 |
| add_comm | 1011 | 1860 | 80402 | 58418 | 3.171 | 6.571 |

Arithmetic: 67.5% traced peak reduction versus v0.3 DAG, ~2.18x runtime. 32-entry live cache actually peaks at 13 declarations, with zero reloads in the no-fingerprint benchmark. Zero cache peaks at 62,908 B, 358 reloads and 48.72 ms in the cache sweep. Inference memoization at 64 entries avoids 1,144 charged logical units but increases measured time and allocations; it stays off by default.

Scaling findings: 512 aliases with final forced delta unfolding: 359,684 -> 213,602 B, 479 reloads at 32 entries; 512 repeated proofs: 163,076 -> 185,192 B despite only one live cached declaration, because metadata and per-frame costs dominate; fanout: 205,815 -> 214,388 B, 354 reloads. At 128 entries on fanout, liveness uses 257 reloads vs LRU 383. This is not a universal memory or storage win. Total process memory changes are small relative to the startup baseline in this environment and are not statistically established.

Historical v0.3 Windows and Linux JSON are included. The arithmetic DAG had +58.0% traced peak vs text on Linux but -14.1% on Windows. The linked workload increased traced peak on both. Different Python/OS/hardware prevent attribution to any single variable. v0.4 Windows results are still needed. The linked v0.4 fixture is deliberately different from v0.3: it forces a final transitive type-alias unfold rather than only declaring Nat successor links.

## Files and validation

- `seedlean.py`, `seedlean_dag.py`, `reference_dag.py`, original tests and fixtures: copied unchanged from the exact v0.3 ZIP.
- `seedlean_stream.py`, `test_stream.py`: new implementation and 43 additional tests, including nine seeded graph families, differential kernel checks, all 31 extracted theorem fingerprints, collisions/corruption inherited, wrong-context inference, private snapshot integrity, resource exhaustion and atomic failure.
- `stream_test_results.txt`, `arithmetic_stream_results.json.txt`, `replay_results.json`: observed results. Four separate process replays with different cache settings reproduce all 31 frozen fingerprints and 21,596 work units.
- `library_benchmark.json`, `scaling_benchmark.json`, `graph_tradeoffs.json`: measured results; benchmark scripts regenerate fixtures deterministically.
- `BASELINES.txt`: original archive hashes. `README_v03.md`, `SHA256SUMS_v03.txt`, `BASELINES_v03.txt`: original metadata preserved. `SHA256SUMS.txt`: this release manifest.

No external packages are required, but Python itself is not included. No claims of Lean interoperability, independent kernel validity or operating-system hard memory limits are made.
