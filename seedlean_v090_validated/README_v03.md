# SeedLean v0.3.0 | Certificate Compression Algebra

SeedLean is a small Lean-inspired dependent-type proof checker, not an implementation of official Lean. v0.3 adds a binary, structurally shared certificate layer to the **unchanged v0.2 mathematical kernel**. Python 3.10+ recommended; no external Python dependencies. Tested on Linux Python 3.13.5. Windows validation pending.

## Quick start (Windows PowerShell)
Extract the ZIP alongside `seedlean_v01` and `seedlean_v02`, not over them.

```powershell
cd "$HOME\Projects\seedlean_v03"
py -3 seedlean_dag.py --version
py -3 -m unittest -v
py -3 seedlean_dag.py check arithmetic.sld
py -3 seedlean_dag.py pack arithmetic.sl add_comm -o compact.sld
py -3 seedlean_dag.py check compact.sld --expect add_comm=21f912feb3d5b61743d337b48bc5eb68c070be262a868ed3a33edac513bdb67b
py -3 seedlean_dag.py inspect arithmetic.sld
py -3 seedlean_dag.py unpack compact.sld -o compact.sl
py -3 seedlean.py check compact.sl
py -3 benchmark_dag.py
```
Linux/macOS: replace `py -3` with `python3`. The original `seedlean.py` remains version 0.2.0, intentionally; the new CLI is `seedlean_dag.py`. `pack` without target names packs every declaration; with names, it retains the union of the syntactic type-and-value dependency closures, in original declaration order. `.sl` is the original text format; `.sld` is the binary format. `inspect` verifies first and reports structural statistics from canonical re-encoding. `unpack` verifies reconstructed text before writing. Outputs are atomically replaced after verification; do not select a destination you want to preserve. Input path cannot be overwritten. `--steps N` before the command controls the existing per-declaration kernel budget.

Expected: 102 tests; arithmetic 45 declarations / 31 theorems / 0 user-declared axioms / 21596 kernel work units. Compact `add_comm`: 9 declarations / 7 theorems / 7772 units, 1011 bytes. All 31 statement fingerprints match the baseline, and the declaration objects themselves round-trip exactly.

## Design and trust boundary

- Intern syntactically identical de Bruijn terms, across all statement and proof roots. Hash each leaf from its canonical tag and literal; hash compound terms from their tag and ordered child addresses, domain-separated SHA-256. A hash match is accepted for sharing only if its exact structural record matches. A different record at the same address fails closed. Addresses are recomputed, not stored per node; compact integer references represent shared nodes on disk.
- Scope is not a node property. A variable's meaning depends on its binder context. Never cache typing or validity based solely on a hash. Decode constructs immutable shared tuples; the unchanged kernel validates every declaration, including binder scope and type checking. No trusted proof-result caches, no new logical axioms, no unchecked admissions.
- Content addresses identify syntax, not semantic equivalence, validity, or the meaning of named constants in different environments. Old statement fingerprints bind referenced constant definitions; explicit `--expect` pins the intended statement. A file checksum detects corruption, not authorship or malicious substitution. Recomputing a checksum does not bypass the checker. Authenticity requires trusted external pins/signatures.
- This is a proof-certificate container, not a globally minimal proof optimizer. It preserves declaration order and original term structure. Canonical means deterministic for the same ordered environment, not for every permutation or definitionally equal proof. Alpha-renaming is naturally canonical via de Bruijn indices.

## Binary wire format (v1, magic SLD 03)

All integers are shortest unsigned LEB128 (0..2^32-1). Name = byte length followed by ASCII identifier bytes. No whitespace or optional fields.

1. Four bytes `53 4c 44 03`, followed by 32-byte SHA-256 of ASCII `SeedLean DAG v1; kernel 0.2; ` + `seedlean.NAT_PROFILE`. This is a format/kernel-profile label, not attestation of the actual executable. The release manifest pins the actual kernel source.
2. Node count, then node records in first-encounter postorder over ordered declaration roots (type then value; left then right). Tags 0=sort, 1=variable, 2=constant, 3=Pi, 4=lambda, 5=application. Sort/variable carry one integer; constant carries a name; binary nodes carry two prior zero-based node IDs. Every node must be reachable and structurally unique. Forward references, cycles, duplicate nodes, noncanonical ordering, invalid names or integer encodings are rejected.
3. Declaration count; each declaration is kind byte (0=def, 1=theorem), name, type root ID, value root ID. The checker admits declarations sequentially, so missing or forward declaration dependencies fail. No separate trusted theorem directory.
4. SHA-256 of the complete preceding payload (32 bytes), no trailing bytes.

Node address = SHA-256(`SeedLean/node/v1\0` + record tag + canonical atom payload or two 32-byte child addresses). For collisions, the pool compares exact canonical child IDs or atoms. Because all prior node IDs are unique, distinct structural nodes cannot be merged even when a digest collides. The whole-file checksum and node digests are distinct mechanisms. Injected fake digest functions exist only as Python test seams, not CLI options.

Limits: 8 MiB file, 100,000 unique nodes, 10,000 declarations, 1,024-byte names, term depth 150, 250,000 expanded occurrences per declaration (both terms), 2,000,000 total expanded occurrences, sort <=9999, variable index <150. Preflight expansion counts are computed bottom-up without expanding shared trees. These limits constrain certificate representation; they are NOT a hard bound on process memory, normalization, reporting, or CPU time. The original `.sl` reader retains its original limits. Failures due to resource limits are not mathematical refutations. Use OS sandboxing for hostile inputs.

## Reproducibility and tests

`test_seedlean.py` and `test_inductive.py` are byte-identical to v0.2 (62 inherited tests). `test_dag.py` adds 40 tests: all 31 statement pins and per-theorem closures, 36 seeded target portfolios (101–109), 90 one-bit corruptions, forced digest collisions, re-check of malformed but checksummed input, scope/type misuse, expansion bombs, canonicality, independent expansion and closure checks, exact shared-object identity, alpha-renaming and deterministic fresh CLI replays under PYTHONHASHSEED 101 and 109. `reference_dag.py` separately decodes valid bounded fixtures into *unshared* trees; it shares the mathematical kernel but not the production codec. It is a test oracle, not an independent proof kernel or hostile-input parser.

`test_results.txt`, `arithmetic_dag_results.txt`, `packed_dag_results.txt` and `benchmark_results.json` record executed results. `baseline_v02_arithmetic_results.txt` is the original reference output, and matches the DAG check byte-for-byte. `baseline_v02_benchmark_results.json` retains prior measurements; benchmark methods differ, so compare v0.3 text vs v0.3 DAG under the new matched procedure instead. `SHA256SUMS.txt` covers release payload files except itself. `BASELINES.txt` records unchanged archive hashes and original kernel hash. Prior release ZIPs are not embedded (to avoid redundant storage).

## Benchmark observations (Linux Python 3.13.5)

| Fixture | Text bytes | DAG bytes | Unique / expanded nodes | Text / DAG peak traced B | Text / DAG retained traced B |
|---|---:|---:|---:|---:|---:|
| tiny | 21 | 90 | 2 / 2 | 16076 / 5796 | 2196 / 2221 |
| demo | 2169 | 946 | 197 / 460 | 53024 / 75483 | 38569 / 31535 |
| arithmetic | 7015 | 3157 | 557 / 1652 | 153731 / 242872 | 139048 / 85910 |
| add_comm | 2697 | 1011 | 222 / 580 | 79282 / 80402 | 57653 / 34155 |
| repeated_512 | 35328 | 7257 | 7 / 5120 | 432479 / 169220 | 418131 / 119488 |
| chain_512 | 16888 | 10712 | 1025 / 2046 | 313653 / 556948 | 299701 / 234032 |

`benchmark_dag.py` constructs deterministic synthetic workloads. Three timed trials (median), three independent traced allocation trials, one fresh process peak observation per mode per fixture. Warmup and garbage collection are outside timing/tracing. Source check uses original streaming parser. DAG check includes reading, structural validation, shared tuple creation and admission. Both exclude fingerprint reporting. Stage measurements separately show source batch parse, DAG decode, and kernel-only admission (prebuilt terms excluded). Retained allocations are live at measurement end, not a measurement of just the term graph. Tracing is not process RSS, and temporary allocations may dominate. Fresh process peak includes interpreter, imports, allocator and environment overhead; startup peak matched ending peak on this host, so no RSS saving is established. Windows process peak uses GetProcessMemoryInfo (not yet tested). Timings are small and noisy; no universal speedup is claimed.

For the arithmetic library, storage fell 55%, retained traced allocations fell 38.2%, but peak traced allocations rose 58%. For 512 copies of the identity theorem under distinct names, peak fell 60.9%. The chain's peak increased 77.6%. Kernel-only work units are identical for each text/DAG pair. The DAG therefore solves structural storage sharing, not memory-bounded normalization. Gzip-compressed text is smaller than the raw DAG in all six fixtures (arithmetic 1399 bytes vs 3157). Gzip is a storage comparison only, not a verified shared representation; its decompression/verification costs were not benchmarked. Fixed headers also make tiny DAGs larger than text.

## Limitations and next steps

No new mathematical constructs in v0.3; no Lean/Mathlib interoperability. Kernel soundness is not formally proved, and independent codec verification is not independent mathematical verification. No proof irrelevance, arbitrary inductive families, or context-sensitive normalization cache introduced here. The decoder loads the entire bounded DAG and metadata, and the kernel may construct unshared intermediate terms; peak memory can increase. v0.4 should investigate streaming metadata, last-use liveness, bounded caches with context-sensitive keys, and measured time/space tradeoffs, with v0.3 as a frozen baseline.
