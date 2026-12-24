# SeedLean v0.8.5 — Typing Inversion and Regularity Algebra

**Candidate release.** Native Lean 4.36.0 verification of the new source is
pending. This is an additive expansion of the exact v0.8.4 validated archive;
neither earlier sources, tests, native receipts, nor fingerprints are modified.

## Mathematics

Frozen declarative calculus: Nat, zero, succ, universe-indexed Nat recursors,
sorts, de Bruijn variables, Pi, lambda, application, and symmetric untyped
conversion. No new calculus rules are added to HasType or Conv.

* HeadTyping records the last non-conversion rule, with original HasType
  premises. strip_conversion removes an arbitrary trailing conversion chain,
  returning a head typing and a Conv witness. generation_reconstruct recovers
  the typing given formation of the final type.
* Six generation/inversion theorems recover constructor-specific premises
  modulo Conv. They do **not** assert literal type uniqueness or that a
  conversion-free derivation exists throughout the whole tree.
* Primitive formation includes an explicit symbolic construction for recType u
  at every natural universe u, including the impredicative u=0 case. No
  primitive-formation axiom or recursor-free restriction is introduced.
* Lookup and global formation: lifted tail-relative context types and admitted
  global types have sorts, using checked environment, well-formed context and
  previously verified declarative weakening/substitution/transport.
* typing_regularity: CheckedEnv e and WellFormedCtx e g and HasType e g t a
  imply existence of u with HasType e g a (sort u). Application uses Pi
  inversion on the formation proof of the function type, then dependent head
  substitution. It does not need Pi injectivity.
* delta_subject_reduction: a looked-up declaration can unfold at **any**
  result type of its constant, given CheckedEnv and WellFormedCtx.
* beta_subject_reduction_if_pi_injective: root beta preservation from a
  single typing judgment follows under an explicit PiInjective e hypothesis,
  plus CheckedEnv and WellFormedCtx. PiInjective is a definition, not an
  assumed global axiom or proved fact.
* Counterexamples: malformed tail context, unchecked global with an open
  type, and zero with a convertible nonliteral Nat alias. They distinguish
  context/env regularity, typing, and syntactic equality.

All 27 new named theorems are **candidates** until native audit succeeds.
175 prior theorem audits and 1,606 prior examples are preserved. Proposed
total: 202 audits and 1,726 examples (120 new). No sorry, admit, native_decide,
or new axioms in the new spec. Native audit rejects all errors, warnings,
sorryAx or unapproved axioms, missing/reordered markers, and baseline axiom
drift. It does not prove the soundness of Lean itself.

## Python scope

seedlean_inversion.py reads strict JSON (primitive-only user environment).
It checks tail-relative context formation, exact head syntax and premise
types, and formed head and claimed result types. Exact source inference may
abstain if conversion is needed internally. The two existing independently
implemented checkers (syntactic kernel and semantic NbE reference) recheck
each local premise and both head/claimed types. The claimed type may differ
by conversion (example provided), but its formation is checked exactly.
Independent paired traversal checks lift and substitution outputs; fixture
controls additionally use named syntax. These are finite executable checks,
not a formal refinement proof of Python. No proof of completeness is claimed.
No user declarations are accepted by the new CLI.

The --compact option drops the two explicit result type trees, retaining hashes,
sizes, and counters. It does not eliminate verification or make a
standalone certificate. Bounds are logical work/input/context/depth bounds,
not guaranteed RSS bounds. The current implementation reconstructs at most
two immediate premises, not a complete derivation tree. It repeats certain
local context checks; compact output is a serialization optimization only.

## Reproduction (Windows PowerShell)

Extract to a new folder, preserving all old project folders. Run inside
the extracted seedlean_v085 directory:

    py -3 verify_release_v085.py
    py -3 -m unittest discover
    py -3 inversion_fixtures.py
    py -3 seedlean_inversion.py inversion_demo.json --compact
    py -3 inversion_audit.py check
    py -3 replay_dependent080.py
    py -3 verify_inversion_benchmark085.py inversion_benchmark_v085.json

The 31 original theorem fingerprints must match. Expect 2 exact supported
closures and 29 abstentions; exact inference is intentionally incomplete.

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    & $Lean436 --version
    py -3 inversion_audit.py native --lean-exe "$Lean436" --timeout 1800 --state windows_inversion_v085_state --receipt windows_inversion_v085.json

44 stages, including all prior fixture stages. The changed core must compile
again; do not migrate v0.8.4 checkpoints. If the timeout expires, rerun the
identical command to resume. Local limit is configurable up to 7200 seconds.
A native diagnostic is a rejection, not a timeout; retain logs and send the
diagnostic. Never report acceptance just from completion markers. A receipt
is written only after successful audited completion.

    py -3 inversion_audit.py receipt windows_inversion_v085.json
    py -3 benchmark_inversion085.py --repeats 3 | Out-File -Encoding utf8 windows_inversion_benchmark_v085.json
    py -3 verify_inversion_benchmark085.py windows_inversion_benchmark_v085.json

Send the new receipt and optional benchmark JSON for validated packaging.
No native run was performed in the packaging environment (Lean unavailable).

## Soundness boundaries

- Historical v0.8.4 native receipt: consistency ACCEPT (not independently
  repeated on Windows, not cryptographic attestation).
- v0.8.5 native inversion and regularity: pending.
- Pi injectivity, general raw subject reduction, normalization, confluence,
  type uniqueness, algorithmic completeness, Python implementation soundness:
  UNPROVEN. No new unconditional root beta or root iota claim.
- External meaning: UNVERIFIED.
- Resource exhaustion: ABSTAIN, never ACCEPT.

The earlier restricted, locally justified subject reduction remains intact.
