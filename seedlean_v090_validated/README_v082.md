# SeedLean v0.8.2 — Substitution Composition and Naturality Algebra

**Additive candidate release.** Python regression and independent syntax checks
have been run. The 79 inherited Lean audits and their Windows native receipts
are preserved byte-for-byte. Native verification of the **new** Lean source is
pending; native Lean 4.36.0 is unavailable on the packaging host. Do not infer
a theorem from a completion marker or from a Python test.

## Mathematical contract

All terms use the existing de Bruijn representation, newest binder at index 0.
Substitution maps are simultaneous (the images are in the target context, not
recursively rewritten by the same substitution). A binder extends a renaming
by `upRen(r)(0)=0, upRen(r)(i+1)=r(i)+1`; it extends a substitution by
`upSub(s)(0)=var 0, upSub(s)(i+1)=ren succ (s(i))`.

The new Lean specification uses total functions on natural indices. Its
36 new audited theorem **candidates** include:

- Renaming composition: `ren q (ren r t) = ren (q ∘ r) t`.
- Mixed renaming/substitution fusion in both orders.
- Substitution identity, composition and associativity of the composed image
  functions: `psub q (psub s t) = psub (fun i => psub q (s i)) t`.
- Binder-extension coherence for renaming and substitution, including
  compatibility with the existing cutoff-based lift and map operations.
- Equivalence of recursive binder extension and the frozen `mapAt`, at every
  protected depth. In particular, `mapAt q d (mapAt s d t)` equals
  `mapAt (fun i => mapAt q 0 (s i)) d t`.
- Application / beta naturality, **without a scope or typing hypothesis**:
  `mapAt s d (subst x 0 b) = subst (mapAt s d x) 0 (mapAt s (d+1) b)`.
  This discharges the explicit commutation premise of Context081.map_app.
- Stability of declarative Conv under mapping **when all looked-up global
  values are closed**; the CheckedEnv corollary uses the old scope theorem.
  This covers the frozen beta, delta, iota, and congruence rules.
- Local application transport from mapped function and argument typings;
  local conversion transport from mapped typing, target type formation, an
  original conversion, and a checked environment. A composition transport
  corollary rewrites an already established sequential typing judgment.
- Explicit capture and sequential-vs-simultaneous counterexamples.

No new axioms, placeholders or admission rules are intentionally added.
The candidate audit requires all 79 inherited plus all 36 new axiom reports,
all eight completion markers, pinned Lean 4.36.0, zero warnings/errors,
no sorryAx, and the historical axiom sets unchanged. Only the actual native
run can establish whether these proof candidates elaborate successfully.

## Executable algebra

`seedlean_naturality.py` has four modes. All inputs use version "0.8.2".
JSON arrays use the frozen tags: s (sort), v (var), c (primitive constant),
p (pi), l (lambda), a (app). Context entries are tail-relative.

| Mode | Input | Result |
|---|---|---|
| compose | n,m,k,sigma,tau,term | Two independent structural replay paths agree: sequential and fused |
| rename | same, with variable-only images | Composition of finite renamings |
| beta | n,m,sigma,argument,body | Naturality of head substitution with binder extension |
| typed_compose | source,middle,target,sigma,tau,term,type | Three independently dual-checked context maps (first, second, fused); equality of terms and types |

Maps require complete scoped image vectors, including unused entries. Typed
mode checks well-formed contexts, each variable-image typing, source typing
and target typing/formation, in the empty user environment. It uses the
frozen exact checker and two independent checkers (kernel and semantic
oracle). No general conversion search is promised; exact checking can
abstain on legitimate judgmental equality. Syntax modes do **not** assert
typing, derivation admission or preserved external meaning.

Runtime map replay uses the prior paired traversal that checks every node
without materializing a second output tree. The separate named-variable
oracle uses alpha-safe identifiers, rather than de Bruijn lifts; it is
exercised in deterministic fixtures, not a third mandatory runtime checker.
766 positive and 12 negative cases are reproduced (seeds 101..109,
32 trials/seed). Of the positive cases: 290 composition, 181 renaming,
290 beta, 5 typed. All negative cases fail or abstain.

Resource policy: 256 KiB JSON input, maximum 64 context/image entries
(including the new binder in beta mode), inherited depth/expanded-node/work
limits, bounded canonical output hashing. No hard process RSS or disk cap.
Each kernel has its own bounded work counter; logical work is separately
charged. Compact results omit mapped terms and images but retain canonical
SHA-256 and byte lengths; reproducing requires the request and verifier.
Failure exit 1, resource/unsupported exact judgment abstention exit 2,
success exit 0. No output receipt on native failure. Hashes are not proof
tokens or signatures.

## PowerShell verification

Extract this archive into a **new** directory (no overwrite of v0.8.1).
Run from that directory:

```powershell
py -3 verify_release_v082.py
py -3 -m unittest discover -v
py -3 naturality_audit.py check
py -3 seedlean_naturality.py naturality_dependent_close_demo.json --compact
py -3 seedlean_naturality.py naturality_nested_beta_demo.json --compact
py -3 seedlean_naturality.py naturality_noncommute_demo.json --compact
py -3 seedlean_naturality.py naturality_bad_image_demo.json --compact
$LASTEXITCODE
```

Expected: 689 tests OK; typed composition DUAL_ACCEPT; syntax certificates
ACCEPT and typed_certificate NOT_CHECKED for beta/renaming; bad unused image
ABSTAIN (exit 2). The check command regenerates source and exercises the
named oracle, plus replays consistency of the archived v0.8.1 receipts and
benchmark. Its historical-native ACCEPT does not constitute fresh native
v0.8.2 execution. The 31 fingerprint closures can be replayed separately:

```powershell
py -3 replay_dependent080.py | Out-File -Encoding utf8 windows_replay_v082.json
```

Native Step (5): PowerShell is sufficient; VS Code is optional for diagnostics.

```powershell
$env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
$Lean436 = (elan which lean).Trim()
& $Lean436 --version
py -3 naturality_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_naturality_v082.json
$LASTEXITCODE
```

Expected **only if** the new Lean proofs check: native_naturality_specification
ACCEPT, 115 total audited theorems, 907 total examples, exit 0. Diagnostics,
unexpected axioms, warnings, timeouts or incomplete transcript block acceptance.
Do not overwrite a receipt. If failure, upload the console error (first
diagnostic, not just final marker). If successful, separately check consistency:

```powershell
py -3 naturality_audit.py receipt windows_naturality_v082.json
py -3 benchmark_naturality082.py --repeats 3 | Out-File -Encoding utf8 windows_naturality_benchmark_v082.json
```

Upload the native receipt and benchmark JSON for validation, not screenshots
alone. Receipt checks are consistency checks for reported native execution,
not independent execution or cryptographic attestation. The generated full
source is included; native wrapper regenerates it from frozen source and the
new specification, not from the standalone generated file.

## Results and limitations

See naturality_tests_v082.txt (689 tests); replay_v082.json (all 31
fingerprints matched, 2 exact-supported and 29 exact abstentions);
naturality_audit_v082.json; and naturality_benchmark_v082.json.
The benchmark compares **both** paths with scope checks and paired structural
replay, separate untraced timing and tracemalloc trials, and fresh-process
peak RSS. It also includes end-to-end full/compact reporting. Prebuilt inputs
are excluded from timed syntax stages; intermediate canonical bytes are
expanded representation size, not Python allocation or RSS. Fused path
reuses substituted images, but eagerly maps even unused images, so the
unused-vector workload is a deliberate negative performance result. Final
expanded output digests and sizes must match between strategies.

### Soundness boundaries

- Historical v0.8.1 native specification: ACCEPT (archived receipt consistency).
- New v0.8.2 native specification: UNVERIFIED pending pinned Lean run.
- General typed simultaneous substitution and dependent subject reduction:
  UNPROVEN. Still missing general head-context weakening, lifting of typed
  images under dependent binders, and a full induction on HasType with
  coherent type formation. Tail weakening is not head weakening.
- Untyped conversion stability requires closed global values; does not imply
  untyped conversion preserves scope or that all equivalent terms are typed.
- Python implementation soundness / Python-to-Lean refinement: UNPROVEN.
  Finite independent tests and native mathematical theorems are distinct.
- External meaning: UNVERIFIED. No completeness, normalization, unrestricted
  Lean interoperability, proof-irrelevance extension, or hard RSS guarantee.

## Frozen lineage

All 259 files of the exact validated v0.8.1 archive are included unchanged,
including earlier manifests, 643 inherited test identities, all theorem
fingerprints, and the Windows receipts. No previous release is replaced.
The new manifest lists every package payload except itself; it checks
integrity, not authenticity. Supply the old ZIP as an optional positional
argument to verify_release_v082.py to check its pinned archive digest.
