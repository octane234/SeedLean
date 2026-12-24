# SeedLean v0.5.1 — Semantic Provenance Algebra

A separate, experimental provenance layer over the unchanged SeedLean v0.5 frontend and v0.2 mathematical kernel. Python 3.10+ standard library (tested on Linux Python 3.13.5; Windows pending for this release). The inherited 83 v0.5 archive files and all six earlier ZIP archives are frozen by SHA-256. No old files are modified. This is not official Lean or a formal proof of kernel soundness.

## Quick start (PowerShell)

Extract to `$HOME\Projects\seedlean_v051`, alongside prior releases. From there:

```powershell
py -3 verify_release_v051.py
py -3 -m unittest -v
py -3 seedlean_provenance.py compile arithmetic.sl5 -o arithmetic_v051_bundle
py -3 seedlean_provenance.py verify arithmetic.sl5 arithmetic_v051_bundle --mode disk
Get-FileHash arithmetic.sld, arithmetic_v051_bundle\certificate.sld
py -3 seedlean_provenance.py expand arithmetic_v051_bundle\receipt.slp -o expanded_receipt.json
py -3 seedlean_provenance.py inspect arithmetic_v051_bundle\receipt.slp
py -3 replay_provenance.py
py -3 benchmark_provenance.py --max-scale 128 | Tee-Object windows_provenance.json
py -3 benchmark_provenance.py --max-scale 512 --fixture repeat_512 --repeats 1 --memory-repeats 1 | Tee-Object windows_provenance_512.json
```

Use a new output directory or filename each time; writes refuse to overwrite existing outputs. `inspect` is structural only, not proof or source verification. `verify` expands the receipt, reruns original elaboration and compares exact artifacts, then verifies the captured DAG with the requested v0.4.1 path. Expected arithmetic SHA-256: `1f5cc22cd61467bdb1697c602e419fe9a5ac764c2b357ac15a11e4a47aafa541`. Existing v0.5 JSON bundles can also be used as parents or verified directly. Receipt extension `.slp` is new; proof `.sld` is unchanged.

## Scoped revision

```powershell
py -3 seedlean_provenance.py compile scope_demo.sl5 --scope scope_old.json -o old_scope_bundle
py -3 seedlean_provenance.py verify scope_demo.sl5 old_scope_bundle --scope scope_expanded.json
$LASTEXITCODE
py -3 seedlean_provenance.py revise scope_demo.sl5 scope_demo.sl5 old_scope_bundle --old-scope scope_old.json --scope scope_expanded.json -o ambiguous_bundle
$LASTEXITCODE
py -3 seedlean_provenance.py revise scope_repaired.sl5 scope_demo.sl5 old_scope_bundle --old-scope scope_old.json --scope scope_expanded.json --audit -o repaired_bundle
py -3 seedlean_provenance.py verify scope_repaired.sl5 repaired_bundle --scope scope_expanded.json --mode disk
```

Expected old verification: `STALE` (3). Expected unmodified source revision: `REJECT` (1), no output bundle. Explicit repair: `ACCEPT` (0), 2 of 3 declarations reuse prior elaboration, one elaborates again. The old DAG is still mechanically valid. The CLI always validates the parent with complete source replay before using it. A process-local `Session` can amortize parent validation across revisions; it is not a serialized trust token. Its internal objects must not be mutated by untrusted Python code. The command `--audit` separately compares the whole incremental result against fresh elaboration. Ordinary `verify` always performs fresh replay. Source, scope and proof are not authenticated by hashes; an external trust anchor or human review is required for identity and intent.

### Reuse invariant (restricted frontend)

For each admitted declaration, define a dependency commitment as SHA-256 over the declaration content hash, implicit signature and sorted direct dependency commitments. This is computed topologically, including primitive profile identifiers. The evidence address binds source slice hash, dependency commitment, visible candidate commitment (for `assumption` and implicit inference), decisions, logical costs, implementation and resource contract. Source positions and unrelated prefix edits do not invalidate local evidence. The full reconstructed legacy receipt nevertheless contains the new source positions, prefix chain, source/scope hashes, and external obligations. A candidate commitment includes all currently visible scoped candidates and their transitive dependency commitments, including failed candidates (conservative). Addition of a candidate that is not visible yet does not change the earlier search. Any change to source slice, relevant transitive dependency, visible search domain, or resource/implementation contract prevents reuse. Declaration edits that elaborate to the same content and signature can leave downstream commitments unchanged.

Every reused declaration is freshly admitted by the kernel; the logical work budget charges its original elaboration cost as well as current admission. New declarations elaborate normally. The whole DAG is rebuilt and rechecked. The report's `elaboration_work_avoided` is actual skipped old frontend ticks, not saved total CPU instructions; costs of parsing, hashing, checking, compression and fresh parent replay are separate. No proof-checking shortcut or claim of global minimal invalidation is made. Search invalidation is conservative with respect to the finite candidate domain, not a complete semantic dependency calculus for arbitrary Lean. Full replay is the final source assurance path. The `revision.json` report is a diagnostic, not an independent trusted receipt.

## Compact receipt format SLP1

40-byte header: four magic bytes `SLP1`, 4-byte big-endian uncompressed payload length, 32-byte SHA-256 of the canonical payload. Remaining bytes are a zlib stream of canonical JSON with fixed-position header/record fields, dictionary-coded dependency names, and a sorted content-addressed dictionary of tactic/implicit decision blocks. Address collisions fail closed (structural comparison at interning and address checks when decoding). Derived scope and prefix hashes and dependency hash maps are reconstructed exactly. Declaration evidence addresses are derived via `inspect` or revision, not separately stored. Canonicality is defined on the uncompressed payload; compressed bytes can differ across zlib versions. Noncanonical payloads, unused dictionary entries, invalid indices, duplicate keys, bad checksums and trailing bytes are rejected. The decoder bounds compressed bytes, raw expansion, tables, and conservatively charges the expanded legacy receipt before materializing repeated decision blocks. It still constructs a full receipt in memory and has no hard OS RAM guarantee. Compilation checks that the output round-trips before publication. Compact encoding is lossless relative to canonical v0.5 receipt JSON, not a new semantic assurance model.

## Alternatives, conflict repair, directional contracts

```powershell
py -3 seedlean_provenance.py compile transport_demo.sl5 -o transport_bundle
py -3 seedlean_provenance.py alternatives transport_bundle\certificate.sld formal_step alternate dependent_alt back
py -3 seedlean_provenance.py transport transport_bundle\certificate.sld transport_contract.json
py -3 seedlean_provenance.py repair repair_demo.json
```

`alternatives` checks named closed theorem candidates against the target proposition using the kernel. A candidate depending transitively on the target is **not** independent replacement evidence; it is labeled `DEPENDS_ON_TARGET`. `compare-alternatives OLD.sld NEW.sld TARGET CANDIDATES...` checks both environments, reports `SURVIVES`, `REVALIDATED`, `LOST` or `NOT_AVAILABLE`, and emits old/new closure commitments. This is a diagnostic portfolio of explicitly supplied named theorems, not an exhaustive witness discovery engine, local tactic alternative cache or an automatic change to proof selection. The target must exist in both environments. All proofs in input DAGs are checked before portfolio analysis.

`repair` intersects old portfolio with optional `retained`, then returns all inclusion-minimal hitting sets of unhit edges. The example yields `{C}` and `{B,D}`. Finite feature limit 16, edge count 4096, edge entries 65536, 4 million charged edge checks. Infeasible empty edge yields no repair; already satisfied yields the empty repair. Feature strings are abstract labels supplied by the caller, not automatically authenticated proof evidence. No unsupported inference about the real world is made.

`transport` checks proposition endpoints IH, FH, FC, IC and three named checked theorems in the directions IH→FH, FH→FC, FC→IC (up to kernel definitional equality), then independently checks their explicit composition IH→IC. The result binds contract labels and exact dependency closure. It is a formal bridge between supplied **formal propositions**, not proof that IH/IC express the user's real-world intentions. External intended-meaning correspondence remains `UNVERIFIED`. Transport is rechecked on every call; no persistent trust in old contracts.

## Benchmarks and audit

`provenance_benchmark.json` (three timing, two traced-memory and one process trial per fixture) and `provenance_scale512.json` (single exploratory trial) compare original canonical receipt, gzip-only baseline, compact uncompressed representation, compact compressed representation, receipt encode/decode, full elaboration, incremental revision with prebuilt parent, cold parent replay, compact replay, and end-to-end parent-inclusive traced state. Fresh process peak includes interpreter/imports, native allocations and platform overhead; traced allocations omit native allocations. Values are separate not additive. Compact compilation benchmark is in-memory compile+encode (excludes file writes and publication round-trip guard). Process cold revision compiles a new validated parent rather than reading an existing on-disk bundle; warm timing excludes parent construction. Cold replay timing includes validated-parent reconstruction and replay but excludes disk IO. No reliable total process RAM reduction is established. Zlib state and expanded receipt can make peak memory higher despite smaller disk storage. Repeated tiny proofs do not necessarily benefit in runtime from warm reuse; hashing and whole-kernel replay dominate. The 512-declaration case was measured once, not a scaling theorem.

52 new unittest methods plus all 238 inherited tests; 45 seeded differential revisions, independent reachability checks, 108 exhaustive finite conflict models, reference receipt decoder, inherited reference DAG decoder, corruption and amplified dictionary checks, forged checksummed evidence rejected by full replay, candidate-scope expansion/transitive revision controls, circular alternatives rejected, formal transport composition independently admitted. `replay_provenance.py` exercises two clean compiles of each library, four full/disk checks per library, stale and ambiguous revision controls, two audited repairs and the standalone repair/alternative/transport examples. This is operational evidence, not a formal soundness proof. All prior SCT E01/E02 investigation packages are untouched; these are SeedLean implementation tests only.

Exit codes: 0 success for requested operation, 1 reject (malformed/invalid/ambiguous), 2 abstain (budget or memory exhaustion), 3 stale (context/source/contract mismatch for a previous receipt). Successful diagnostic operations do not imply all alternative candidates or conflict models are feasible. External obligations always remain explicitly unverified.
