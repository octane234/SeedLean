# SeedLean v0.8.3 — Validated Typed Binder Algebra

Historical Windows native binder specification: ACCEPT. The original
candidate and native hotfix are preserved byte-for-byte. Their original
pending statuses remain immutable historical records; use this additive
validation record and verifier for the current release status.

## Verification

- 330 hotfix files preserved (including 316 original candidate files).
- 757 Python regression tests rerun successfully on the packaging host.
- All 31 original theorem fingerprints replayed: identical frozen JSON;
  2 exact-supported closures, 29 exact abstentions.
- Windows Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
- 25/25 completed native stages; 150 theorem audits (35 new).
- 1,431 formal examples (524 new); 9 axiom-free theorems (1 new).
- Zero sorryAx-dependent audited theorems.
- 17 adversarial receipt mutations rejected, separate from Python tests.
- Reported successful Lean stage elapsed-time sum: 560.9400689001195 s.
  Includes completed core and batches across resumed invocations, excludes
  the failed timeout attempt, setup and other wall-clock overhead.
- Corrected source: 681523 bytes; SHA-256
  71b6b28774b63519f1403e6d73d39c82852f3549a4285f9021a0e5f5eaca3286.
- Original uploaded Windows receipt and benchmark retained verbatim.
  The receipt checks are consistency checks of reported Windows native
  execution, not cryptographic attestation or fresh native execution here.

## Checked mathematical boundary

The psub_typing theorem establishes simultaneous substitution transport in
the frozen declarative HasType relation: if HasType e g t a, CheckedEnv e
and TypedSub e g h s, then HasType e h (psub s t) (psub s a).

The new checked theorems include typed renaming, head weakening,
typed binder extension, typed substitution composition, head substitution,
typed root beta and finite typed-image transport. The last derives the
mapped endpoint from the exact checked images and a source derivation
without separately assuming a target endpoint check. TypedSub is a
pointwise typed-image contract; it does not alone assert well-formed
contexts. Explicit well-formedness hypotheses apply to corresponding
context-preservation theorems. The root-beta statement requires explicit
typing premises and is not blanket subject reduction for arbitrary raw
conversion. The original failed proof probe remains archived as REJECT;
only the minimally corrected source received native acceptance.

Neither runtime/Python implementation soundness, unrestricted dependent
type theory, nor external mathematical meaning is proved. Audited Lean
axioms are the allowed predecessor axioms; nine of the 150 audited
theorems are axiom-free. A receipt is not proof of its own authenticity.

## Windows benchmark

The prior submitted Windows benchmark was checked again for deterministic
output, independent named-oracle equality, timing/allocation medians and
reported process memory consistency. It was not independently remeasured.

The 24-binder syntax workload produced an identical 4,702-byte expanded
image table. Direct/iterated reported median times were 3.3186/79.0998 ms;
traced peak allocations were 18,390/38,262 bytes; logical work was
1,616/38,760. These are workload-specific results, not a universal speed
or hard memory guarantee.

## PowerShell

Extract into a new directory, rather than overwriting the hotfix.

    cd "$HOME\Projects\seedlean_v083_validated"
    py -3 verify_release_v083_validated.py
    py -3 verify_windows_evidence_v083.py

Expected: release integrity PASS, historical_native_binder_specification
ACCEPT, receipt_consistency ACCEPT; benchmark consistency ACCEPT.
Optional:

    py -3 -m unittest discover
    py -3 audit_windows_evidence_controls_v083.py
    py -3 replay_dependent080.py

No new native execution is required to check the archived receipt. The
original hotfix runner retains its inherited 420-second per-invocation
limit; preserve it unchanged. If a new native run is desired, use a new
state directory and a new receipt filename; resume as needed. Future
releases may allow longer local Windows execution budgets without
changing the archived hotfix. AI experiment limits do not constrain local
Windows execution as a general project policy.
