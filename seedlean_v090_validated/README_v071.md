# SeedLean v0.7.1 — Kernel Refinement Algebra

This release adds explicit local proof derivations for the restricted model in SeedLean v0.7. No inherited file is modified. It is not a proof of full Python kernel soundness and is not general Lean interoperability.

## Evidence levels

1. Original v0.7 archive: preserved byte-for-byte. Its original Lean files contain the known naming collisions. Use the separately integrated `SeedLeanFormal_v2.lean` and `SeedLean07_FormalAudit_v2.lean` instead.
2. Corrected v0.7 model: the user ran the exact corrected full audit on Lean 4.36.0 and supplied a screenshot with both completion markers, exit code zero, and the 27 axiom reports. The recorded user attestation is not an independently captured native process receipt. The corrected full audit contains all 233 original examples. Only the reserved identifier `scoped` and constructor `Constant.rec` were renamed. Three named theorems are axiom-free; the others use standard Lean axioms, including one with `Classical.choice`. No `sorryAx` appeared in the reported audits.
3. New v0.7.1: the Python producer constructs derivations and the rule replay checks them separately. All 31 original theorem fingerprints are preserved. The frozen substitution kernel and independent NbE checker also admit the selected declarations. `compare` checks each retained local operation against actual frozen kernel operations. This is a finite differential correspondence, not a universal implementation proof.
4. New generated Lean source constructs concrete `HasType`, `Conv`, `Admissible`, and `CheckedEnv` proofs of the corrected model. These are **unverified proof candidates until native execution succeeds**. The native runner regenerates the source and requires successful exit, no diagnostics, no `sorryAx`, exact ordered axiom audits, and completion markers. Lean was unavailable in the build environment. The previous v0.7 validation and v0.6.1 native arithmetic validation do not establish that these new files compile.

## What a refinement trace proves locally

A trace is bound to the exact parent certificate bytes, target list, selected certificate bytes, and the release contract (hashes of the frozen kernel, model, independent checker, corrected Lean sources and the refinement implementation). Verify the release integrity first. Hashes detect identity changes, not authenticity of a maliciously replaced release.

The compact `.slr` format is canonical ASCII JSON, a shared expression dictionary, backward-only proof indices local to each declaration, zlib compression, magic/version and SHA-256 checksum. The producer prunes proof rows not reachable from the statement/body admission roots and prunes unreachable term nodes. The verifier checks each supplied row and both roots; it does not trust the producer, pruning decisions, or the checksum as evidence of mathematical validity. The replay also accepts well-formed unpruned traces. The dictionary uses structural equality and exact indices, not hash-only merging.

Typing nodes carry the entire tail-relative binder context. Their rule premises correspond to the corrected model's `HasType` constructors. For a variable, lift the selected context entry by its index plus one. For a Pi, check both domain and codomain sorts, and apply `piLevel`. For a lambda, check the domain sort and the body in the extended context. For application, provide the function Pi type, argument typing and capture-avoiding substitution result. For conversion, provide the term's original typing, a conversion derivation, and a separate typing derivation establishing that the target type inhabits a sort. This target formation condition is stronger than an unchecked conversion claim. Constants may refer only to the checked prefix or fixed Nat primitives.

Conversion rows are reflexivity, symmetry, transitivity, beta, delta, zero/successor iota and constructor congruence. They correspond to the intentionally **untyped** `Conv` relation in v0.7. They do not establish well-formedness by themselves. Scope checking and typing roots are mandatory. Each beta/application substitution and variable lift is recorded as a local input/output certificate; the producer uses the actual frozen operations, the replayer uses an independent named-binder algorithm. The generated Lean proof checks equality of the corresponding formal operation and concrete result, and consumes those equality proofs via `Eq.mp` in the typing/conversion constructors.

Only after the complete local derivation and two admission roots are validated does a declaration become available to later groups. The native source builds a `CheckedEnv` proof for each prefix and ends with a concrete `CheckedEnv` theorem for the entire selected environment. The source includes the byte-identical previously validated full v2 audit, followed by shared model terms and explicit local proofs. All previous 27 axiom reports plus each new admission theorem and the final environment theorem are required by the native log parser. There is no unchecked proof admission in the new source generator.

The generator reconstructs a derivation using a separate producer algorithm and existing kernel operations; it does not instrument every internal call of the frozen kernel. Some conversion or inference claims may be unsupported or exhaust resources. `compare` independently checks retained local claims against the frozen executable operations, but no universal theorem asserts that all successful Python calls produce a trace or that all traces correspond to every internal step. No claims of normalization, subject reduction, dependent substitution typing preservation, completeness, or full implementation soundness are made.

## Quick start (PowerShell)

Extract the ZIP beside earlier versions, then:

```powershell
cd "$HOME\Projects\seedlean_v071"
py -3 verify_release_v071.py
py -3 -m unittest -v
```

Prebuilt traces are included; there is no need to regenerate them before checking. Start small:

```powershell
py -3 seedlean_refine.py verify demo.sld identity_refinement.slr --target identity
py -3 seedlean_refine.py native demo.sld identity_refinement.slr --target identity --timeout 420 --receipt windows_refine_identity.json
```

The native command requires Lean 4.36.0. It rechecks the exact corrected v0.7 audit plus the new identity admission and final environment theorem. If it fails, run the included source directly from Projects and inspect the first errors:

```powershell
lean IdentityRefinementAudit.lean 2>&1 | Tee-Object identity_refinement_log.txt
$LASTEXITCODE
Get-Content identity_refinement_log.txt -TotalCount 50
```

Next, audit the dependency closure of addition commutativity (9 declarations):

```powershell
py -3 seedlean_refine.py verify arithmetic.sld add_comm_refinement.slr --target add_comm
py -3 seedlean_refine.py compare arithmetic.sld add_comm_refinement.slr --target add_comm
py -3 seedlean_refine.py native arithmetic.sld add_comm_refinement.slr --target add_comm --timeout 420 --receipt windows_refine_add_comm.json
```

Only after those native checks succeed, try the full arithmetic model proof (45 declarations). The generated Lean file is substantially larger than the v0.6.1 native expression audit; compilation can be expensive. The timeout is per subprocess, not a CPU or RAM guarantee.

```powershell
py -3 seedlean_refine.py verify arithmetic.sld arithmetic_refinement.slr
py -3 seedlean_refine.py compare arithmetic.sld arithmetic_refinement.slr
py -3 seedlean_refine.py native arithmetic.sld arithmetic_refinement.slr --timeout 420 --receipt windows_refine_arithmetic.json
```

To inspect generated source or rebuild a trace (use fresh output names):

```powershell
py -3 seedlean_refine.py lean-source arithmetic.sld add_comm_refinement.slr --target add_comm -o AddCommRefinementAudit.lean
py -3 seedlean_refine.py trace arithmetic.sld --target add_comm -o fresh_add_comm.slr
Get-FileHash add_comm_refinement.slr, fresh_add_comm.slr
py -3 seedlean_refine.py verify arithmetic.sld add_comm_refinement.slr --target add_comm --replay-only
```

`verify` defaults to dual checking with the two frozen Python algorithms in addition to local trace replay. `--replay-only` disables those two admissions; the tests independently disable the frozen inference, conversion, lifting and substitution functions and demonstrate that replay still succeeds. `compare` is a separate differential check, not required by rule replay.

## Failure and resource policy

Exit codes: 0 = requested checks accepted, 1 = rejected, 2 = abstained for resource exhaustion or missing/incompatible native Lean. The local trace checker is bounded by 8 MiB compressed input, 32 MiB expanded JSON, 50,000 unique term rows, 150,000 proof rows, term depth 100, per-term expansion 200,000, plus a separate logical work budget (default 3,000,000). The original certificate decoder and kernels retain their own limits. These are structural/work counters, not total CPU/RAM bounds; the full trace and selected environment are retained, and some work before or after replay is not included in the local counter. JSON decoding, tuple hashing, context metadata and Lean elaboration are separate costs. No hard memory cap is claimed. `--work 1` on a trace replay should abstain. Failed CLI generation does not publish a trace; failed native checks do not issue a success receipt. Existing output paths are rejected. Native source and executable are trusted locally; synthetic transcript tests are not actual native validation.

## Reproducibility and costs

```powershell
py -3 replay_refine.py | Tee-Object windows_refine_replay.json
py -3 benchmark_refine.py --fixture arithmetic --repeats 3 | Tee-Object windows_refine_benchmark.json
py -3 benchmark_refine.py --fixture repeat_512 --repeats 1 --skip-process | Tee-Object windows_refine_512.json
```

`refine_replay_results.json` records deterministic exact trace and generated source digests for identity, demo, add_comm and arithmetic. Two fresh source-only processes reproduced the entire output. `refine_benchmark_arithmetic.json` and `refine_benchmark_512.json` contain separate timing and traced-allocation trials. Input bytes are prebuilt for each stage; generation includes construction and encoding, replay includes decode. Fresh-process high-water readings include interpreter/startup and, for replay, prior trace preparation. The benchmark does not measure native Lean runtime or native memory. The repeated fixture is a single exploratory trial. The `.slr` representation adds explicit derivation evidence and therefore need not be smaller than `.sld`; ordinary gzip of the same shared JSON is slightly smaller than `.slr`, which includes its checksum and framing. Pruning is backward reachability, not a globally minimal derivation search.

The package intentionally preserves negative results. More assurance generally costs storage, computation and memory. A successful native replay would prove concrete model judgments for that selected environment, not a universal Python refinement theorem. External human intended meaning remains unverified.
