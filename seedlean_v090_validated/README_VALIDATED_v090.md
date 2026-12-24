# SeedLean v0.9.0 — Validated reported native canonical normalization

The supplied Windows receipt passed the exact frozen plan and source/module
identity checks, all eleven stages, all 28 new theorem audit records, marker
order, log hashes, permitted axioms, zero diagnostics and exact receipt fields.
All 148 new Lean examples and 28 new theorem audits passed as reported.
The reported successful-stage time sum is 215.98639770038426 seconds
(including 147.3 seconds for CanonicalCore). All 668 original v0.9.0 candidate
ZIP members are retained byte-for-byte, including every earlier release.
No theorem statements, proof scripts or checker rules are altered.

Cumulative formal evidence: 380 theorem audits, 80 axiom-free theorems
(5 new), 0 sorryAx dependencies, 2371 examples. The 80 historical stages
were not rerun as part of the 11 new stages. Native execution was not
independently repeated in the packaging environment, and the receipt is
not a cryptographic attestation.

The accepted specification establishes uniqueness of reachable normal forms
in checked environments; conversion iff equality of supplied normal reducts;
preservation of typing along normal reduction within the previous subject
reduction hypotheses; and a constructive evaluator/reduction proof for
the closed zero/succ/add arithmetic fragment. The arithmetic evaluator
has a canonical numeral result and decides conversion in checked environments.
The embedding uses actual Nat recursor reduction in the unchanged calculus.
This is weak normalization of the fragment, not strong normalization of all
paths. Full-calculus canonicity, general normalization, strong normalization,
Python implementation soundness, and external meaning remain unproven/unverified.

The prior local benchmark was checked for exact bytes, deterministic fields
and reported medians; timings and allocations were not remeasured by the
consistency checker. No Windows benchmark was supplied. The candidate's
historical pending labels remain untouched; this additive seal records
the validated reported native result separately.

Verification from the extracted validated folder:

    py -3 verify_release_v090_validated.py
    py -3 verify_windows_evidence_v090.py

The uploaded receipt is already included. No native rerun is necessary.
Preserve the successful original Windows v0.9.0 state at
seedlean_v090/windows_canonical_v090_state, including CanonicalCore.olean
and the pinned SubjectCore.olean and BinderCore.olean imports, for subsequent
native stages.

Optional checks:

    py -3 -m unittest discover
    py -3 replay_dependent080.py
    py -3 replay_canonical090.py

Fresh cumulative replay passed all 949 Python unit tests, all 31 historical theorem
fingerprints, and the identical 36-vector arithmetic digest across two fresh
subprocesses.
