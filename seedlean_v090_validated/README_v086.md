# SeedLean v0.8.6 — Conversion Rigidity and Pi Injectivity Algebra
Candidate, additive to the byte-identical v0.8.5 validated release. No previous
kernel rules or receipts are modified. Lean 4.36.0 is the target. Native Lean
is unavailable in the packaging environment; every new theorem and Lean
example is a candidate until the native audit succeeds.

## What the mathematics says

* Reduces is reflexive/transitive closure of the frozen RawStep; Join means a
  common forward reduct. Each directed reduction and each join implies Conv.
* The Pi head survives every forward raw step, including in unchecked
  environments. Projection of a common reduct gives a separate common reduct
  of domains and of bodies. The reverse direction also holds. Thus explicit
  common-reduct witnesses imply component conversion without assuming
  confluence, normalization, or well-typedness.
* A sort has no raw reduct. Join between sorts forces equal universe levels;
  Pi and sort cannot have a common forward reduct.
* **Conditional**: confluence of RawStep implies every Conv judgment has
  a common forward reduct, which implies PiInjective and SortRigid. This
  bridges the previous conditional root beta preservation theorem. Confluence
  is an explicit unsolved premise, NOT an added axiom.
* **Conditional**: in a CheckedEnv, PiInjective and SortRigid imply uniqueness
  of typing up to Conv, by induction over HasType. No unique syntactic type,
  cumulativity, normalization, or decision procedure is asserted.
* **Adversarial**: invalidEnv from v0.8.4 contains an open declaration value
  (var 0). Under lambda, delta may capture this variable; beta can return an
  arbitrary argument. The resulting Conv relates the bad constant to every
  term, in particular two distinct normal sorts. This refutes unrestricted
  confluence for arbitrary Env, not confluence for checked environments;
  nor does universal conversion refute PiInjective itself. Closure and
  environment admission matter.

The 37 new theorem candidates, 106 new Lean examples (including explicit root
iota witnesses), and 202 prior theorem audits / 1726 prior examples yield a
51-stage candidate plan with 239 total audits / 1832 examples. Counts refer
to named audited declarations and example declarations, not independent
mathematical breakthroughs.

## Python
seedlean_rigidity.py checks bounded beta-only common-reduct witnesses using
the existing direct de Bruijn substitution and independent named-binder
replay. Primitive-only, scoped syntax, no typing claim. Both branch paths are
explicit. Pi component paths are extracted and separately replayed. No
history of all intermediate trees is retained. Empty branch paths permit
reflexive witnesses. A rejected witness is NOT proof of nonconvertibility.
Unrestricted delta and iota are not supported by this executable checker,
although the formal closure includes both rules. No Python refinement theorem
is claimed. Full/compact reports both perform the same validations; compact
drops the common term and projected paths and requires original input and
verifier to reproduce. No guaranteed RSS saving or proof compression.

## Windows PowerShell
Open a fresh extraction folder; retain v0.8.5 separately.

    py -3 verify_release_v086.py
    py -3 -m unittest discover
    py -3 replay_dependent080.py
    py -3 rigidity_audit.py check
    py -3 seedlean_rigidity.py rigidity_demo.json --compact

For a fast optional proof-only diagnostic, use the previous successful
fixture-hotfix state (the exact BinderCore.olean hash and reported Lean
version must match the v0.8.5 Windows receipt):

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    & $Lean436 --version
    py -3 rigidity_audit.py probe --lean-exe "$Lean436" --timeout 1800 --prior-state "$HOME\Projects\seedlean_v085_fixture_hotfix\windows_inversion_v085_fixture_hotfix_state"

If the previous compiled module is not available, skip the probe. Probe
acceptance does not produce the full audit receipt. Run these for full audit:

    py -3 rigidity_audit.py native --lean-exe "$Lean436" --timeout 1800 --state windows_rigidity_v086_state --receipt windows_rigidity_v086.json
    py -3 rigidity_audit.py receipt windows_rigidity_v086.json
    py -3 benchmark_rigidity086.py --repeats 3 | Out-File -Encoding utf8 windows_rigidity_benchmark_v086.json

The native runner replays all predecessor fixture batches, compiles a new
combined core, checks exact audit order and allowed axioms, rejects errors,
warnings and sorryAx, and resumes verified checkpoints on timeout. The timeout
is local wall time (1800 seconds by default, up to 7200), not the AI budget.
Use the same state on genuine timeout; don't alter files in the state.
Historical receipts are consistency evidence, not cryptographic execution
attestation. A native successful audit checks the exact formal statements and
fixtures, not general raw confluence or Python correctness.

## Local evidence
848 Python regression tests passed (826 previous plus 22 new), 31 historical
fingerprints replayed identically (2 exact closures supported, 29 abstentions).
The 56 named beta witnesses include 9 seeds 101–109, capture avoidance,
crossed paths, nested binder and reflexive paths; 22 test methods include
adversarial malformed witness, wrong endpoints, independent replay
disagreement, resource bounds, and audit failures. Benchmark deterministic
fields and actual measured trials are bundled. Native new results pending.
