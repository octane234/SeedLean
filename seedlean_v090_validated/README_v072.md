# SeedLean v0.7.2: Refinement Compression Algebra

This is an additive release. All v0.7.1 files and previous archives are frozen. The mathematical rule checker (`seedlean_refine.Replay.record`), kernel, NbE oracle and corrected formal model remain unchanged. No universal soundness or new metatheorem is claimed.

## Usage (Python standard library; Windows PowerShell)

```
py -3 verify_release_v072.py
py -3 -m unittest -v
py -3 seedlean_refine_stream.py verify demo.sld identity_refinement.srx --target identity --dual
py -3 seedlean_refine_stream.py native demo.sld identity_refinement.srx --target identity --timeout 420 --receipt windows_stream_identity.json
py -3 seedlean_refine_stream.py native arithmetic.sld add_comm_refinement.srx --target add_comm --timeout 420 --receipt windows_stream_add_comm.json
py -3 seedlean_refine_stream.py native arithmetic.sld arithmetic_refinement.srx --timeout 420 --receipt windows_stream_arithmetic.json
py -3 replay_refine_stream.py
py -3 benchmark_refine_stream.py --fixture arithmetic --repeats 1 --skip-cache-sweep
py -3 benchmark_refine_stream.py --fixture repeat_512 --repeats 3 --skip-cache-sweep
py -3 benchmark_refine_cache.py
```

New native runs require Lean 4.36.0. Use fresh receipt names. `native` streams the exact old source into a temporary file, verifies all ordered audit names and completion markers, exit status, and rejects diagnostics and unapproved axioms. It uses the inherited subprocess timeout and capped log reading. Native Lean was unavailable in the release environment; no new native acceptance receipt is issued. Three regenerated sources match byte-for-byte the previously validated v0.7.1 source, including the complete 27-theorem/233-example baseline. The Windows screenshot attestation is separate from native receipts; the three original JSON receipt files were not provided. Preserve them in your v0.7.1 directory; do not replace them with this attestation. No claim that the new wrapper has been run against real Lean yet. No change to axiom audits.

## Format and replay

`.srx` begins `SRX\x02`, then a single zlib member of canonical length-prefixed records and SHA-256 of the decompressed record stream. Unsigned integers are shortest-form base-128 varints (31-bit maximum); occurrence IDs are zigzag deltas resetting at each chunk. Header contains exact frozen trace contract, targets and parent/selected hashes. Records in order: header, unique terms in child-before-parent order, unique contexts as term IDs, exact rule templates (rule code, context ID, input/output IDs, local premise indices and parameters), declaration group headers and occurrence chunks, end. A template is shared syntax only, not a cached typing judgment. Each occurrence is independently checked with full binder context and admitted declaration prefix. References are local to a group and backward-only. Both admission roots are checked before the declaration is available. All original rule occurrences and formal obligations are preserved.

The streaming decoder bounds decompression, record size, aggregate rows, terms, depth and expansion. A private SQLite database stores validated structural records, group occurrences and exact last-use indices. The reader consumes and validates the complete compressed member and digest before mathematical replay. An independent reference reader reconstructs the old trace object. Replay uses the frozen local rule checker with bounded term/context/template and scope caches and a bounded premise cache. Last use includes the admission roots. Evicted premises may be reconstructed from validated row data only within the same already-checked prefix. The logical replay work counter does not charge index SQL reads or reconstruction; separate counters expose those costs. `--dual` additionally runs both frozen Python mathematical checkers. Default is independent rule replay without rerunning those algorithms.

`pack` converts a v0.7.1 trace and checks it first; this conversion retains the original trace in memory. For other theorem closures, first use `seedlean_refine.py trace arithmetic.sld --target NAME -o NAME.slr`, then `seedlean_refine_stream.py pack arithmetic.sld NAME.slr --target NAME -o NAME.srx`. Reuse the exact target list during verification. The original proof producer and parent DAG decoding are not streamed. The full selected declaration environment and fingerprints remain resident. Lean proof generation writes one line at a time, reproducing the original source byte-for-byte. Native Lean's own memory and compilation time are not improved by this unchanged source and are not bounded here.

## Resource contracts and failure

`--premise-cache` and `--term-cache` are entry counts, not byte bounds (default 32/64); `--page-kib` is SQLite's suggested cache size (default 128); `--max-disk-bytes` caps SQLite main database pages (default 256 MiB), not all filesystem use. `--work` caps logical rule work (default 3,000,000). Source generation additionally enforces `--max-source-bytes` (default 8 MiB). The inherited limits include 150,000 proof occurrences, 50,000 terms, depth 100, 200,000 expanded nodes per expression, 32 MiB uncompressed stream and 8 MiB compressed input. Source rendering can reconstruct terms and perform disk lookups; source size/structural contracts do not impose an exact work cap on rendering. SQLite native memory, transient nested term references, sort workspace, interpreter and parent environment are outside the entry bounds. Private temporary storage assumes a non-malicious OS/user and SQLite; no adversarial concurrent modification of private files is supported. Publication uses a same-directory temporary file and hard link (NTFS supported); refuses overwriting. If hard links are unsupported, the operation fails safely. Exit codes 0 ACCEPT, 1 REJECT, 2 ABSTAIN; disk-full, missing Lean, work and source budget exhaustion abstain in CLI. No output receipt for failed native checks.

## Measurements

See `stream_benchmark_arithmetic.json` (one completed trial after combined run timed out), `stream_benchmark_512.json` (three trials) and `stream_cache_benchmark.json` (single trials per cache). End-to-end Python allocations include file reading, decoding, preflight and replay; source measurements include writing the file. Tracemalloc excludes native SQLite allocations. Process high-water results are not stage-exclusive and are exploratory. Arithmetic old/new trace bytes 37,807/34,313, peak replay allocations 3,444,588/370,180 bytes, source generation peaks 7,170,910/370,292 bytes; temporary SQLite index 475,136 bytes. For 512 repeated proofs: 2,775/2,033 trace bytes, 5,632 checked occurrences but only 11 templates. Zero cache is not necessarily optimal. Native runtime figures 28.548, 38.929, 90.046 seconds are prior Windows observations, not new benchmarks. Source sizes and proofs remain identical. zlib re-encoding is deterministic within the same runtime; exact compressed bytes need not match across library versions. Exact decoded trace, source, and theorem fingerprints are the invariants. See `stream_replay_results.json` for preserved source hashes and logical counts.
