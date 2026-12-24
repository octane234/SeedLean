# SeedLean v0.4.1 · Metadata Compression Algebra

A verification-layer update, not a new type theory. The v0.2 kernel, v0.3 DAG and v0.4 stream code are copied unchanged from the released v0.4 ZIP. All four previous archives were checked against their recorded SHA-256 hashes and left unchanged. Forty-four inherited files are byte-identical (three release metadata files have a `_v04` suffix). No external Python package is required; this release uses the standard-library SQLite module.

## Quick start (Windows PowerShell)

Extract next to the existing versions, then:

```powershell
cd "$HOME\Projects\seedlean_v041"
py -3 verify_release.py
py -3 seedlean_meta.py --version
py -3 -m unittest -v
py -3 seedlean_meta.py check arithmetic.sld --mode disk
py -3 seedlean_meta.py check arithmetic.sld --mode disk --env-entries 0
py -3 seedlean_meta.py check arithmetic.sld --mode auto --full-hint-bytes 0
py -3 seedlean_meta.py check arithmetic.sld --mode disk --steps 1
$LASTEXITCODE
py -3 replay_meta.py
```

Expected: 183 tests pass (145 inherited + 38 new); 45 declarations, 31 theorems, zero user-declared axioms, 21,596 kernel work units for arithmetic; all 31 frozen fingerprints agree. The exhausted command returns 2 (ABSTAIN). `verify_release.py <directory-containing-prior-ZIPs>` optionally checks the four earlier archives as well. The inherited `.sls` stream checker and `.sld` full checker remain available. v0.4.1 uses `.sld` directly; no new wire format or conversion is required. `seedlean_dag.py pack arithmetic.sl add_comm -o compact.sld` generates an extracted certificate, checked by `seedlean_meta.py check compact.sld --mode disk --expect add_comm=21f912feb3d5b61743d337b48bc5eb68c070be262a868ed3a33edac513bdb67b`.

## Architecture and resource contracts

The full path validates and admits the complete DAG; the disk path treats the same SLD as a shared cross-declaration dictionary. The bounded reader copies the original bytes to a private temporary snapshot, validates canonical varints, node topological order, content-address uniqueness (duplicate or collision fails), declaration roots, expanded size and first-encounter canonical numbering, and checks the complete checksum and EOF. It never admits a declaration during preflight. Each declaration is scanned for references and only its reachable dictionary subset is materialized during checking. No global Python tuple graph is retained in disk mode. A private SQLite unique hash index and name-to-integer index are disk-backed; SQLite has a 64 KiB page-cache hint, no mapped database, and a maximum page-count contract. The file-backed CSR edge list uses four-byte big-endian indices and an eight-byte row-start vector. Reverse propagation computes transitive last use. Packed arrays store offsets, sizes, depth, roots, SHA-256 addresses, declaration hashes and liveness. The backing data and indices exist only for the current verification; there is no persistent trusted cache. A reload reconstructs exactly the admitted declaration from integrity-checked snapshot records. Unadmitted names are inaccessible. The original kernel checks every declaration; inference memoization is the inherited context-sensitive cache, disabled by default.

Let N be unique dictionary nodes, D declarations, E direct dependency edges. Persistent packed vector payload is exactly `49*N + 69*D + 8` bytes. Conservative packed allocation charge adds N canonical-visit bytes and 16*(D+1) sweep bytes; these are not simultaneously resident. Edge disk payload is `4*E`; SQLite page overhead and original SLD snapshot are separate. Variable-length names are in SQLite, not a global Python dictionary. A declaration-local map, work stack, and direct-reference set are transient. Preflight traversal cost scales with the sum of unique reachable nodes per declaration, not only N. Repeated reloads increase dictionary-record reads. A node read is logical record reconstruction, not necessarily physical disk I/O. The SQLite hash index remains on disk after preflight; it is not used to infer types.

`--mode auto` chooses using `512*N + 32*wire_bytes` against `--full-hint-bytes` (default 524288). This is a calibrated heuristic, **not a RAM limit or an optimal selector**. It was revised after observing the initial estimate underpredict two 2048 fixtures. Explicit `--mode full` and `--mode disk` are available. Auto selects disk when nondefault disk-specific or incremental graph/expanded/declaration contracts are supplied. Explicit full refuses nondefault disk-only settings; it does not perform eviction. Full checks declaration/expanded/edge ceilings after full decode, so select disk for incremental preflight limits. `--full-hint-bytes 0` forces disk under auto. No fallback on mathematical rejection.

`--max-plan-bytes` bounds conservative packed payload (default 16 MiB), `--max-index-bytes` bounds SQLite database file pages (32 MiB), `--max-local-nodes` limits per-declaration dictionary nodes, `--max-node-reads` limits record reads across preflight and checking, `--max-bytes`, `--max-nodes`, `--max-decls`, `--max-edges`, `--max-expanded`, `--steps`, `--total-steps`, `--env-entries`, `--env-nodes`, `--infer-entries`, `--infer-nodes`, and `--max-reloads` bound separate resources. `--max-frame` is a legacy SLS-only setting and changing it is rejected. Fixed inherited SLD wire limits apply (8 MiB file, 100000 nodes, 10000 declarations, depth 150, 250000 expanded occurrences per declaration, 2000000 overall). Structural format failures return 1; explicit resource exhaustion, memory/recursion exhaustion and recognized disk exhaustion return 2; success returns 0. Resource errors never produce ACCEPT or partial results. `inspect` is structure-only. SHA-256 integrity is not authenticity, nor proof validity. The private workspace, in-process code and packed manifests are trusted; hostile modification of those manifests or SQLite by another process with access is outside the threat model. Fingerprint reporting uses the unchanged digest routine and can allocate a dependency closure and JSON representation; it is not bounded by the declaration cache. All counters are logical limits, not hard RSS or CPU limits. Python and SQLite native memory and OS caching are not fully captured by tracemalloc.

## Reproduction

```powershell
py -3 benchmark_meta.py --group library | Tee-Object windows_meta_library.json
py -3 benchmark_meta.py --group scale --max-scale 128 --repeats 1 --memory-repeats 1 --skip-process | Tee-Object windows_meta_128.json
py -3 benchmark_meta.py --group scale --min-scale 512 --max-scale 512 --repeats 1 --memory-repeats 1 --skip-process | Tee-Object windows_meta_512.json
py -3 profile_meta.py --max-scale 512 | Tee-Object windows_meta_plan.json
py -3 profile_meta.py --large-only | Tee-Object windows_meta_2048.json
py -3 validate_selector.py | Tee-Object windows_meta_selector.json
```

The library/128/512 benchmarks compare v0.3 DAG, v0.4 SLS, v0.4.1 full and disk paths. These files and `meta_scale2048.json` contain the **initial** automatic heuristic `512*N + 8*wire_bytes` measured before calibration. The explicit mode data are unaffected; `meta_selector_validation.json` records the final heuristic and reruns all 12 fixtures. The initial combined scaling run timed out before writing results; the separate 128/512 runs completed (single timing/memory trials, no process trials); 2048 was evaluated in a targeted full/disk/auto run, not against v0.4. Library timing is median of 3, allocation median of 2; process one trial per mode, including common benchmark-driver imports. All timed checks omit fingerprints and return summary outputs. Preflight-only returns a summary after closing workspace, and prebuilt-plan checking excludes allocation of that plan. `meta_plan_profile.json` measures live plan, preflight high water and checking high water **including** the plan; no peaks are additive. Kernel-only starts with already decoded terms; arithmetic WHNF probe measures one weak-head normalization, not all normalization intermediates. Fresh child process high-water includes interpreter, native SQLite and imports; tracemalloc cannot account for those directly. Earlier Windows v0.4 raw transcript and extracted JSON, v0.3 Windows/Linux and v0.4 Linux baselines are included. 24 graph configurations are compared to Windows counters in tests.

## Findings (Linux)

The new disk path retains the same 3157-byte arithmetic SLD instead of the 7356-byte SLS. It reduces arithmetic traced peak relative to full DAG (242872 to 106030 B), but increases it versus v0.4 (78972 B); the disk path is slower. At 512 declarations v0.4.1 reduces end-to-end peak relative to v0.4 in all three workloads (repeat 185192 to 77210 B, chain 213706 to 116764 B, fanout 214460 to 96217 B). At 2048 declarations the full/disk peak pairs are 635836/205362, 1509396/311564 and 850783/233053 B respectively. The final selector chooses disk for all three 2048 workloads and chain512; this is calibrated on the same fixtures, not independent predictive validation. The preflight metadata is still linear, disk usage rises above the small input certificate, and SQLite has native memory and I/O cost. Process measurements do not establish reduced total RAM. Windows v0.4.1 performance remains untested. Formal mathematical kernel soundness is still unproved; the independent reader and liveness oracle validate representation/algorithm agreement, not an independent trusted mathematical kernel.
