> **Validated derivative:** See README_VALIDATED_v080.md for the successful native receipt and final correction. The following original candidate documentation is preserved as historical context.

# SeedLean v0.8 — Dependent Soundness Algebra (release candidate)

This additive release starts from the Windows-validated v0.7.2 hotfix.
All 192 files in that ZIP (including its 169 earlier inherited files) remain
byte-for-byte unchanged. The original archives and all 544 existing tests
remain intact. The Windows native evidence ZIP supplied by the user is
embedded unchanged. The v0.8 Python implementation passed 595 tests locally;
the **24 new Lean theorem candidates are NOT yet Lean-checked**. No universal
implementation soundness or consistency theorem is claimed.

## Validation status
- 595 Python tests passed (544 inherited + 51 additional).
- All 31 original theorem fingerprints matched; each dependency closure
  was reconstructed and rechecked. Full library: 45 declarations, 4,659 rows.
- New scope audit: 1,638 typing judgments, 4,104 context entries, 256
  variable lifts, 579 application substitutions, 356 constant-prefix
  lookups and 62 delta-prefix lookups; 3,021 non-typing rows not falsely
  treated as scoped typing judgments.
- 95 deterministic inference fixtures, 10 admission fixtures, 86 positive
  closed controls cross-checked against both existing Python kernels.
  Seeded dependent applications use seeds 101–109; an independent named
  binder model checks lift/substitution on 108 seeded vectors.
- The saved Windows v0.7.2 native receipts (identity, add_comm, arithmetic)
  report ACCEPT on Lean 4.36.0, with 29/37/73 axiom audit records and
  201.672/36.493/90.218 seconds elapsed respectively. Source and 31
  deterministic report fields per receipt were regenerated and matched
  (physical SQLite page size not treated as invariant in this check).
  This does not independently attest execution or repeat native Lean.
- v0.8 fresh native audit: ABSTAIN (Lean absent in build environment).
  Native log-validation tests are simulated, not native verification.
  No new ACCEPT receipt has been issued.

## What "dependent soundness" means here

The frozen declarative model has a dependent `HasType` relation and an
untyped equivalence closure `Conv`. New source
`DependentSoundness_v080.lean` is appended verbatim to the frozen
`SeedLean07_FormalAudit_v2.lean`, together with generated concrete examples.

Candidate metatheorems (24, audited by exact name/order when run):
- Tail-relative context scope, scoped variable lifting, closed primitive
  and checked-environment global types.
- With scoped tail entries and closed global types, a typing judgment's
  **inferred result type** is scoped. The application case uses the
  previously established substitution-scope lemma. Well-formed contexts
  require actual type-formation evidence, a stronger property than scope.
- Typed conversion is a separate relation with both endpoint typings as
  premises; symmetry/transitivity and endpoint scope. The old erased-open
  beta counterexample cannot qualify as such a typed conversion.
- Directional environment extension preserves old exact lookup results;
  conversion, typing and well-formed contexts transport through that
  condition. Checked members retain both typing obligations in the full
  later environment, rather than only their declaration prefix.
- A proof-producing fuelled Lean exact dependent inference algorithm
  returns `Option {a : Term // HasType e g t a}`. Closed exact admission
  produces an Admissible proof, and can extend a CheckedEnv. These functions
  perform **no conversion search**: they accept syntactically matching
  dependent domains and use real capture-avoiding lift/substitution.
  Success soundness candidates are about this Lean function and the model.
  Native execution is pending.

NOT claimed: general typed substitution, context weakening/strengthening,
type regularity (every inferred type itself inhabits a sort), subject
reduction, confluence, normalization, uniqueness of types, consistency,
full kernel adequacy, equivalence of Python and Lean programs, formal
decoder/cache correctness, general Lean interoperability, or external
semantic correctness. Global-extension weakening is not arbitrary context
weakening. A scoped context is not necessarily well formed; the raw model's
variable constructor can refer to a scoped non-type context entry. The
executable Python diagnostic exact_type assumes global lookup data is
already admitted and checks only scope for open contexts. Use exact_verify
for transactional closed certificate admission with both existing Python
kernels enabled by default.

## Commands (Windows PowerShell, inside seedlean_v080)
```powershell
py -3 verify_release_v080.py
py -3 -m unittest -v
py -3 dependent_audit.py check
py -3 seedlean_dependent.py verify arithmetic.sld arithmetic_refinement.srx
py -3 seedlean_dependent.py exact demo.sld --target identity
py -3 replay_dependent080.py
py -3 benchmark_dependent080.py --fixture arithmetic --repeats 2
```

The exact checker is deliberately incomplete. Among the 31 original
theorem closures, only identity and modus_ponens pass its exact closed
admission path; the remaining 29 abstain. In particular, add_comm remains
valid via the existing refinement verifier, but requires conversion beyond
the exact inference fragment. This is a negative result, not a failed
theorem or general rejection.

Native check (use your installed Lean 4.36.0, session-only selection):
```powershell
$env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
$Lean436 = (elan which lean).Trim()
& $Lean436 --version
py -3 dependent_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_dependent_v080.json
```
Expected only **if Lean accepts the candidates**: dependent_specification
ACCEPT, 24 new theorems, 27 original audits, 105 new examples (plus the
233 baseline examples). If Lean reports diagnostics, preserve them and
do not treat the v0.8 theorem candidates as proved. Wrapper regenerates
its own source, requires Lean 4.36.0, successful exit, exact ordered audits
and all markers, no error/warning diagnostics, no sorryAx or unexpected
axioms. Standard Lean axioms propext, Quot.sound, Classical.choice are
whitelisted. Full UTF-8 stdout/stderr is included in the successful receipt.
It refuses existing receipt names and publishes only after successful checks.
The included SeedLean080_DependentAudit.lean is a deterministic readable
combined source; the native wrapper regenerates from frozen inputs and
does not accept supplied Lean scripts.

## Scope and admission replay
The wire format .srx remains byte-identical; no new mathematical kernel or
trusted certificate encoding is installed. The new audit first uses the
unchanged hotfix replay_index; by default both old mathematical checkers
also run. A second streaming pass through the same private SQLite index
uses an independent scope traversal, fresh prefix map and independent
de Bruijn operations, recomputing variable shifts and application
substitutions from context and checked local function premises. It
independently checks constant and delta lookup bindings. It does not
replace the rule checker or use untyped scope as an equality certificate.
No cross-prefix proof cache. On failure, no success report is published.
This adds checks rather than additional compressed data. The prior
Windows cursor closure fix is retained, with a new cleanup regression.

Exact inference uses no global normalization, memoization or conversion.
Python result agreement is tested, not formally established. A false exact
judgment or no matching syntactic type is an ABSTAIN for the fragment,
not evidence of full-kernel rejection. Malformed scope/shape is rejected.
The `--replay-only` diagnostic disables the two frozen kernel checks;
exact output then marks admission_status UNVERIFIED. Normal exact output
requires dual checks (DUAL_ACCEPT), and has formal_exact_checker UNVERIFIED.

## Resource contracts
Inherits the v0.7.2 decoder/index contracts. Separate logical work meters:
`--work` (frozen replay or exact operations) and `--audit-work` for the
post-replay scope checker, both default 3,000,000. Exact checker has
`--fuel` 0..101 for depth, independent expanded term/depth checks (100
depth; 200,000 expanded nodes per inspected term), context depth 100.
Intermediate allocation and equality operations consume logical work,
but this is not an exact memory bound. Old SQLite page budget and cache
entry limits are unchanged; metadata, page cache, native allocations,
interpreter, selected environment and normalization intermediates are not
identical to representation bytes. Extra parent decoding during audit
may allocate temporary retained data; no guarantee of constant total
memory. Native timeout max 420 s for the total version check + Lean
invocation; log cap is checked after spooling, not an OS disk/RSS limit.
Exit 0 ACCEPT, 1 REJECT, 2 ABSTAIN. No unsafe retry or weakened proof rule.

## Benchmarks
See dependent_benchmark_v080.json: two separate untraced timing and
tracemalloc trials per workload, plus fresh process high-water checks.
The base comparison is v0.7.2 streamed replay without optional dual
checking; the added audit runs the same replay plus the additional scope
audit without optional dual checking. Exact timings are only for
successful restricted workloads and do not imply equivalence. Inputs
generated outside measured operations; file reads, planning, verification
and audit included; tracemalloc excludes SQLite native allocations.
Process high-water includes interpreter/imports/allocator; small differences
are not conclusive. Native v0.8 runtime not measured here.

Linux arithmetic: .srx remains 34,313 bytes; frozen replay median 396.952 ms,
369,618 B traced peak; new audit median 408.509 ms, 434,213 B. Extra scope
work 56,325 logical operations, separately counted from replay work.
Repeat512: frozen replay 167.711 ms; added audit 253.897 ms; exact subset
33.128 ms (replay-only, not a general checker). These are small-sample
exploratory results; no universal speed or memory claim.

Historical native identity time 201.672 s is anomalously high compared with
28.548 s in v0.7.1, while add_comm and arithmetic were comparable to old
38.929/90.046 s timings.
Do not infer causal regression from one observation. For future controlled
native timing, run repeated fresh sessions with fixed Lean version and
report cold/warm state and process memory separately.

## Reproducibility
frozen_v080.json binds the exact Windows hotfix base ZIP and every inherited
file, including prior manifests, tests, axiom audits, receipts and benchmarks.
SHA256SUMS_v080.txt hashes each payload, including the new evidence ZIP
and deterministic candidate source. Verify the separately distributed ZIP
digest as an additional integrity check; an unauthenticated hash manifest
alone is not a signature. Earlier historical receipt statuses are not
new v0.8 native receipts.
