# SeedLean v0.8.3 — Typed Binder Extension and Weakening Algebra

**Candidate release: native new proofs pending.** All 293 files of the
validated v0.8.2 archive are preserved byte-for-byte. Python regression,
31 old fingerprints, independent finite controls and prior native receipt
consistency were rerun. No prior source, kernel, rule, proof or receipt is
modified. Native Lean 4.36.0 is unavailable on the packaging host.

## Mathematical target

Contexts are newest-first and tail-relative; the full type of index i
is lift(i+1, 0, ctxLookup(g,i)). v0.8.2 established syntax composition and
naturality. v0.8.3 introduces the following declarative relations:

* Renaming(g,h,r): for each lookup i -> b in g, a lookup r(i) -> c in h
  exists and ren(r,lift(i+1,0,b)) = lift(r(i)+1,0,c) literally.
  Contraction is permitted if the lookup-type equation holds.
* TypedSub(e,g,h,s): for each lookup i -> b in g,
  HasType(e,h,s(i),psub(s,lift(i+1,0,b))).
  This is a pointwise relation on actual source lookups, not endpoint
  rechecking or an assertion of well-formed contexts.

Key new **native proof candidates** (35 total):

1. Renaming composition and extension under a mapped binder.
2. Full declarative typed renaming preservation with CheckedEnv e.
3. Head-context weakening: if HasType(e,g,t,a), then
   HasType(e,b::g,lift(1,0,t),lift(1,0,a)). The raw typing relation does not
   assert that b is formed; the well-formed corollary separately assumes it.
4. Typed binder extension: if TypedSub(e,g,h,s) and CheckedEnv e, then
   TypedSub(e,a::g,psub(s,a)::h,upSub(s)).
   The new variable has its exact lifted mapped domain, and older images
   are weakened, not captured.
5. Full dependent simultaneous substitution for the **frozen declarative
   calculus**, using structural induction on HasType, typed binder extension,
   application naturality, closed global types and mapped conversion:

       CheckedEnv e
       HasType e g t a
       TypedSub e g h s
       -------------------------------------------
       HasType e h (psub s t) (psub s a)

   This proof does not assume target endpoint typing. It is a candidate
   until native Lean checks it. It is not a theorem about Python's checker.
6. TypedSub identity/composition, well-formed binder extension, head
   substitution and root beta preservation with explicit domain, argument
   and body typings.
7. Finite image checker adapter: with complete images and checkImages=true,
   transport a given source typing judgment without a target endpoint
   check in the mathematical proof.
8. Counterexamples: unshifted head renaming, unshifted old image, raw
   typing in a context that is not well-formed.

The new full substitution theorem is feasible because the binder-extension
lemma discharges the binder induction case. It concerns only the existing
syntax, conversion, and typing constructors with a checked environment.
It is not a universal result about every Lean feature, nor a proof of
normalization, confluence, arbitrary untyped conversion preservation of
typing, or general reduction preservation across every rule.

## Executable certificates

`seedlean_binder.py` supports the following strict JSON requests, version
"0.8.3". As previously, s/v/c/p/l/a are sort/index/primitive/pi/lambda/app.
All context vectors use tail-relative entries.

- weakening: source,domain,term,type. Insert a fresh head, shift every old
  variable, and independently verify both source and target.
- renaming: source,target,images,term,type. Every image is a variable,
  and every lifted lookup-type equation must agree literally.
- extend: source,target,images,domain,body,body_type. Independently verify
  the base map on its domain and every image. Extend the maps under the
  mapped domain using a protected new binder and shifted old images.
  Verify the body and body type in both extended contexts.
- beta: target,domain,argument,body,body_type. Check the typed head map,
  contracted body/result, and original redex typing.

The runtime checker retains exact inference and independently replayed
kernel and semantic-oracle checks, including target endpoints. It never
imports native acceptance as an executable proof token. Unsupported exact
judgments can abstain. Input max 256 KiB, max 64 context/image entries,
inherited depth/expanded-node/work limits, bounded output hashing.
Compact reports retain digests and sizes, but omit terms, contexts and images.
They require the original request and verifier for reconstruction.

158 typed positive cases, 216 independent named-variable extension cases,
14 invalid requests failing or abstaining. Separate fixed and seeded tests
101–109, 54 new tests, 743 total tests. Runtime fixture results use independent
named-variable replacement; it is a test oracle, not mandatory third
runtime checker. 31 prior fingerprints match (2 exact-supported, 29 exact
abstentions). No external mathematical meaning is verified.

## Space efficiency

`benchmark_binder083.py` measures direct multi-binder syntax extension
against iterated one-binder extension. Both check complete input/final
vectors and paired structural replay; iteration also checks intermediate
vectors. Thus speed/work differences include the cost of those intermediate
checks. The final image table is independently checked with named variables.
This is syntax-only, not typed multi-context admission.

Four syntax cases (depths 1/8/24 and empty depth 24), and two typed
certificate cases (8/64 repeated holes), three trials, separate untraced
timing and tracemalloc trials. Fresh-process high-water covers syntax
strategies only and includes interpreter/inputs. No hard RSS guarantee.
At depth 24 direct work 1616 vs iterated 38760, final 4702 canonical bytes.
The typed certificate stages include both endpoints, base checks, hashing
and serialization. Compact reports do not represent standalone proof data.

## PowerShell reproducibility

Extract the archive in a new directory. Never overwrite prior releases.

```powershell
py -3 verify_release_v083.py
py -3 -m unittest discover -v
py -3 binder_audit.py check
py -3 seedlean_binder.py binder_dependent_weakening_demo.json --compact
py -3 seedlean_binder.py binder_dependent_rename_demo.json --compact
py -3 seedlean_binder.py binder_dependent_keep_demo.json --compact
py -3 seedlean_binder.py binder_beta_open_demo.json --compact
```

Expected: 743 tests OK; valid demos DUAL_ACCEPT. Adversarial demos
`binder_unshifted_head_demo.json` (REJECT exit 1) and
`binder_bad_unused_image_demo.json` (ABSTAIN exit 2) must not accept.

Native verification (new native proofs are not yet checked):

```powershell
$env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
$Lean436 = (elan which lean).Trim()
& $Lean436 --version
py -3 binder_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_binder_v083.json
$LASTEXITCODE
```

The wrapper regenerates the entire source, verifies the archived v0.8.2
evidence, demands pinned Lean, all 150 ordered theorem audits and 10 markers,
1431 formal examples, zero warning/error diagnostics, no sorryAx and no
unapproved axiom dependencies. Only after actual success does it return
native_binder_specification=ACCEPT and
declarative_typed_substitution=ACCEPT_IN_FROZEN_CALCULUS. No receipt is
written on failure. If a proof error occurs, preserve the first diagnostic.
Do not overwrite an existing receipt.

```powershell
py -3 binder_audit.py receipt windows_binder_v083.json
py -3 benchmark_binder083.py --repeats 3 | Out-File -Encoding utf8 windows_binder_benchmark_v083.json
```

Upload the two JSON files for independent receipt/benchmark consistency
validation. A receipt is reported native evidence, not a cryptographic
attestation. The check command preserves prior historical acceptance but
does not pretend that the new source has executed natively.

## Boundaries

Historical 0.8.2 native ACCEPT; 0.8.3 native specification UNVERIFIED;
declarative typed substitution NATIVE_PENDING; general Python
implementation soundness UNPROVEN; external meaning UNVERIFIED.
Even a successful native run does not establish arbitrary untyped
conversion is type-preserving, completeness, normalization, global
consistency, correctness of the checker, or a hard process-memory limit.
Original receipt and benchmark bytes are archived, never replaced.

The release manifest checks integrity, not authenticity. Optional argument
to verify_release_v083.py is the original validated v0.8.2 ZIP, pinned by
SHA-256.
