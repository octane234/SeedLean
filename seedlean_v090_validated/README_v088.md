# SeedLean v0.8.8 — Iota Confluence and Reduction Integration

Additive native-pending candidate built on the exact v0.8.7 validated archive.
No frozen typing, reduction, conversion, term encoding, or Python kernel changes.
All 536 files from that archive (including rejected historical candidates and
accepted historical receipts) are preserved byte-for-byte.

## Mathematical scope
The new IPar relation adds the existing primitive natural recursor zero/successor
rules to the parallel beta/delta calculus. It does not add any new primitive.
The complete-development relation Dev has a non-redex guard on congruent application:
root redex selection depends on the original source. A freshly exposed redex is
left for the next parallel step. The successor rule duplicates the developed step
and predecessor in the recursive call and its application; both copies must agree.

The candidate proof route is:
1. Renaming, simultaneous substitution, and arbitrary head substitution preserve IPar
   under ClosedValues (all looked-up global values are closed).
2. Primitive successor and partially applied recursor inversion exclude contractions
   at constructor heads and proper recursor prefixes.
3. Complete developments exist; a triangle is proved by induction on a Dev witness.
   Congruence vs. iota is reconciled by partial-spine inversion; iota vs. iota uses
   the induced component steps. Beta vs. beta uses substitution compatibility.
4. Diamond for IPar lifts to its finite reflexive-transitive closure, equivalent
   in both directions to the existing RawStep closure, then to full conversion
   by the already validated conditional Church–Rosser theorem.
5. Closed-value raw confluence, Pi injectivity, sort rigidity, checked-environment
   typing uniqueness up to conversion, and checked/well-formed root-beta preservation
   are candidates awaiting Lean acceptance. The unchecked open-delta counterexample
   is retained, so confluence is not unconditional for arbitrary environments.

35 new theorem candidates; 175 new formal examples. Total target inventory:
324 theorem audits, 2143 examples, 71 resumable stages. A specification-only probe
imports the exact prior Windows BinderCore.olean; it is diagnostic only, not a receipt.
Native verification must check all stages, frozen baseline axiom mappings, permitted
axioms, exact markers, logs, nonzero exit and all warning/error diagnostics.
The existing native receipt for v0.8.7 remains accepted; none is fabricated for v0.8.8.

## Executable checks
The tuple-based de Bruijn developer and separately implemented named-variable
developer are compared on each input. Finite triangle mode independently enumerates
parallel outcomes using named beta substitution and spine-based iota discrimination.
An additional named one-step sequential oracle tests inclusion in the parallel
relation on 85 matched-seed/edge vectors. This is bounded testing, not a general
formal refinement proof of Python. Adversarial fixtures distinguish newly exposed
redexes from redexes already present, overapplication, partial application,
neutral scrutinees, constructor discrimination, and open globals.
Work, expansion, input, depth, and outcome caps fail closed; compact reports omit
the developed output but perform the same checks. Timing and traced allocations
are measured separately, not a hard RSS guarantee. No normalization or
convertibility decision claim. General raw subject reduction, Python implementation
soundness, and external meaning remain unproven or unverified. Native proofs were
not executed here.

## Windows PowerShell
Extract to seedlean_v088. Do not overwrite any previous directory.

    py -3 verify_release_v088.py
    py -3 -m unittest discover
    py -3 iota_audit.py check
    py -3 seedlean_iota.py iota_demo.json --compact
    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()

First run the proof-only probe against the accepted prior Windows native core.
Retain the full diagnostic log if it fails. If the exact core is missing,
skip the probe and run the fresh native audit instead.

    py -3 iota_audit.py probe --lean-exe "$Lean436" --timeout 1800 --prior-state "$HOME\Projects\seedlean_v087_refl_hotfix\windows_parallel_v087_refl_state" 2>&1 | Tee-Object -FilePath iota_proof_probe.txt

After probe acceptance (or if the prior core is unavailable):

    py -3 iota_audit.py native --lean-exe "$Lean436" --timeout 3600 --state windows_iota_v088_state --receipt windows_iota_v088.json
    py -3 iota_audit.py receipt windows_iota_v088.json
    py -3 benchmark_iota088.py --repeats 3 | Out-File -Encoding utf8 windows_iota_benchmark_v088.json

Upload the actual receipt and benchmark JSON after success. No 420-second
local Windows limit is imposed. Rerun the same native invocation if its
bounded session times out; it resumes only from verified checkpoints.
