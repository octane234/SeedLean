> **Validated derivative:** See README_VALIDATED_v081.md for the native ACCEPT receipt, corrected source and Windows benchmarks. Original candidate documentation follows as historical context.

# SeedLean v0.8.1 — Typed Substitution and Context Algebra

**Release candidate: Python and historical native receipt checks pass;
new native Lean metatheorems await verification.**

This additive package starts from the exact validated v0.8 ZIP,
SHA-256 e60548623a87c003c6bfb2e15966bb22aec6d9002a66c6ef3ed8e8f810a1d1fc.
All 225 files from that ZIP are preserved byte-for-byte, including all
595 prior tests, all original receipts and axiom audits, and the original
31 arithmetic theorem fingerprints. No previous release has been edited.
The frozen mathematical kernel, streamed refinement format, existing
proof rules and admission policy are unchanged.

## Mathematical direction

In a tail-relative context, [x : A, A : Sort 1] is represented by the
list [var 0, sort 1]. The full type of its most recent variable is
var 1, not var 0. For a simultaneous map from this context to the empty
context, the image vector [Nat.zero, Nat] replaces x AND its type A.
It cannot be checked as two unrelated types.

For a term t and a list of target-context terms sigma, define the
capture-avoiding map at protected binder depth d:

    mapAt sigma d (var i) = var i                     if i < d
                         = lift d 0 (sigma (i-d))    otherwise

Keep the domain at depth d and the codomain/body of Pi or lambda at d+1.
Application maps both subterms at depth d. This is simultaneous, not
sequential substitution. An image is never traversed as source syntax.

For each source entry a at index i, check the image sigma(i) against
mapAt sigma 0 (lift (i+1) 0 a) in the target context. This accounts for
all dependencies, including unused images. Both contexts must be formed:
every tail-relative entry must itself have a sort in its own tail.

## New executable functionality

seedlean_context.py verifies JSON requests in the empty user environment
(Nat, Nat.zero, Nat.succ, Nat.rec.u primitives supported). It checks:

1. Shape, scope, image cardinality, context limits and fuel/work bounds.
2. Source/target context formation using v0.8 exact inference.
3. Every image's mapped full source variable type and its formation.
4. Source subject and result type, and the transformed subject and type.
5. Independent paired structural replay of the variable replacements and
   lifts, without allocating a second mapped tree. Same-type but wrong
   replacements fail the structural replay.
6. Both frozen Python checkers (direct kernel and independent semantic
   closure/NbE reference) for every typing/formation obligation. Their
   open-context representations are built tail-to-head.
7. For beta: agreement between simultaneous mapping and the frozen
   single-substitution operation, plus exact typing of the redex and
   both independent checkers for redex and contractum.

A successful report is DUAL_ACCEPT for the specific checked request,
not a new theorem admission or proof that Python implements Lean exactly.
Input and mapped output digests bind normalized request and result.
No new trusted wire format or proof-store access is introduced.
Digest-only compact reports are not standalone proofs: retain the request
and verifier to reproduce the result.

Malformed input or independent disagreement => REJECT (exit 1).
Exact inference failure, resource exhaustion => ABSTAIN (exit 2).
Exact mismatch is not a proof of general type invalidity. In particular
a valid conversion-dependent example deliberately abstains.
Successful verification => exit 0; no partial success report.

Example requests:
- context_map_demo.json: instantiate x:A and A together to zero:Nat.
- context_beta_demo.json: instantiate the type parameter in a polymorphic
  identity to Nat, checking the dependent function result.
- context_bad_image_demo.json: reject/abstain even when a wrong image is
  unused by the subject.

## New formal candidates (28)

ContextAlgebra_v081.lean is an additive specification, appended to the
exact native-validated v0.8 combined source, then fixed generated fixtures.
The 51 old audited theorem declarations and 338 old formal examples are
byte-identical. Native verification will attempt 79 theorem audits and
542 formal examples (204 new).

The new theorem candidates fall into these categories:

- General structural map scope, map above scope, weakening lift, identity
  and head-substitution identities; insertion-then-substitution cancellation.
- Actual older-tail context extension: lookup preservation, typing
  preservation for all HasType constructors, and well-formed append.
  This is not arbitrary head weakening or exchange.
- A typed beta-preservation theorem for the head-variable (identity)
  body, with a dependent domain in an arbitrary ambient context; no
  target rechecking assumption in this restricted theorem.
- Local sort/constant/Pi/lambda/application/conversion transport. App
  explicitly requires the syntactic substitution commutation equation;
  conversion explicitly requires conversion evidence for mapped endpoints.
- Soundness of exact type/formation/context checks, recursive typing of
  image lists, variable lookup transport, the joint map checker, source
  and target regularity and scope, and exact beta certificates.
  These are sufficient certificate conditions with target rechecking,
  not an unconditional full dependent substitution theorem.
- Scoped-but-ill-formed context and wrong typed image negative theorems.

All new proofs are candidates until the native wrapper returns ACCEPT.
The native wrapper only runs the internally regenerated source, requires
Lean 4.36.0, a successful exit, all 79 ordered theorem audit reports and
six completion markers, unchanged prior axiom dependency sets, allowed
axioms only (propext, Quot.sound, Classical.choice), no diagnostic errors
or warnings and no sorryAx. The new namespace disables only the
unused-variable and unused-simp-argument style linters. Kernel checking
and the native diagnostic gate are not weakened.

Native Lean is not installed in the packaging environment; the attempt
abstained. Simulated log controls are not a native proof check. Historical
v0.8 ACCEPT evidence is retained and independently checked; it does not
establish any new theorem. The authoritative status for v0.8.1 formal
specification is UNVERIFIED until a fresh successful native receipt.

## Boundaries

No claim of general typed substitution, arbitrary context renaming,
head weakening, type regularity, conversion stability under substitution,
subject reduction, confluence, normalization, completeness, consistency,
universal implementation correspondence, or general Lean/Mathlib
compatibility. The raw frozen HasType relation alone does not ensure
context well-formedness; the context [Nat.zero] admits a variable with
Nat.zero as its raw type. Typed map checks must reject/abstain on that
context. Untyped symmetric conversion may introduce erased open terms.
We do not transport it on the basis of scope alone.

The new Python checker is primitive-only and exact (no conversion search).
The new Lean check functions accept Env parameters, but certificate
soundness is a statement about the frozen declarative HasType relation,
not about arbitrary unvalidated environment admission. Native concrete
fixtures use the empty user environment. Existing library verification
still uses the inherited trusted checking and refinement paths.

## Reproducibility (Windows PowerShell inside seedlean_v081)

    py -3 verify_release_v081.py
    py -3 -m unittest -v
    py -3 context_audit.py check
    py -3 seedlean_context.py context_map_demo.json --compact
    py -3 seedlean_context.py context_beta_demo.json
    py -3 seedlean_context.py context_bad_image_demo.json
    $LASTEXITCODE
    py -3 replay_dependent080.py
    py -3 benchmark_context081.py --repeats 2

Expected 643 tests (595 inherited + 48 new), 31 fingerprint replays,
121 positive and 11 negative context/beta controls, 288 named-binder
syntax comparisons (seeds 101–109), plus the adversarial log controls.
The bad-image example abstains with exit 2.

Native formal verification (one invocation, max 420 s):
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    & $Lean436 --version
    py -3 context_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_context_v081.json

Only if the wrapper prints native_context_specification ACCEPT is
the candidate native-checked. Preserve diagnostics on a failure.
Receipt files are emitted only on success; existing names are not
overwritten. The combined source is SeedLean081_ContextAudit.lean.
Current and previous receipt statuses are kept separate.

## Storage and resource bounds

Input JSON <= 256 KiB; source/target/images <= 64 entries; inherited syntax
depth <= 100 and inspected expanded term nodes <= 200,000. Sort/index
input <= 9999; output and inferred bounds follow inherited checks.
Separate logical work budgets (default 3,000,000) for the exact/map
audit, frozen kernel, and independent reference. Work is not bytes,
RSS, or exact CPU time. Parsing has a byte limit before tree conversion.
Repeated lifted image reconstruction is charged by traversal; output scope
and expansion are checked, not a hard preallocation limit. Mapping
reuses unchanged structure, caches no context results, checks one image
at a time, and uses a paired traversal for structure verification.
Incremental output JSON hashing avoids an expanded canonical byte buffer
for the map digest (full reporting still serializes all output terms).
--compact omits the output pair, not the obligation to reconstruct it.
Native output spooling is bounded on read, not a hard disk/RSS bound.

Linux benchmark: 2 independent untraced timing and tracemalloc trials per
workload; inputs prepared before measurement. Full vs compact includes
report serialization. Separate process high-water samples include
interpreter, imports, decoder state and allocator. No OS memory cap.
Large workload (64 occurrences of the same hole in a binder):
request 4,659 B; expanded mapped pair 33,529 B; full report 34,076 B;
compact 520 B (65.5x smaller report). Median traced peak 225,778 B vs
176,960 B, medians 45.74 vs 47.71 ms. Fresh process high water both
about 17.1 MB; negligible difference at that scale. These are exploratory
small-sample results, not a guaranteed system-memory or runtime gain.
Data in context_benchmark_v081.json. The figures concern reporting and
checking this workload, not compression of arbitrary dependent proofs.

Old manifests and regression reports remain exactly as archived.
Use the new SHA256SUMS_v081.txt and verify_release_v081.py for this release.
