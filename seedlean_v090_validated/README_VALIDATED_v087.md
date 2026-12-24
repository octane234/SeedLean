# SeedLean v0.8.7 validated reported Windows native release
The uploaded native receipt passes consistency verification against the exact
second-hotfix source, 60-stage plan, all 289 axiom audits (58 axiom-free, 28 new),
and 1968 examples. Zero sorryAx dependencies. All 528 second-hotfix files
are preserved verbatim, including the prior candidate's pending statuses.
The prior 886 Python regression tests and 31 theorem fingerprints passed on that
exact candidate. Original and first-hotfix native failures remain documented.
The reported successful-stage sum was 516.568805599818 seconds.

Beta-delta confluence and beta-delta Pi injectivity are accepted subject to
ClosedValues in the frozen formal calculus. Full raw confluence, general Pi
injectivity, general raw subject reduction and Python implementation soundness
remain unproven. Typing uniqueness remains conditional on full rigidity. Native
execution and Windows measurements were not independently repeated here;
receipt consistency is not cryptographic attestation. The local and Windows
benchmark deterministic fields and reported medians were checked again.

PowerShell:
    py -3 verify_release_v087_validated.py
    py -3 verify_windows_evidence_v087.py
    py -3 -m unittest discover
    py -3 replay_dependent080.py
