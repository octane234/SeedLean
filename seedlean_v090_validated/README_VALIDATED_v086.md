# SeedLean v0.8.6 validated reported Windows native release
The uploaded 51-stage native receipt matches the frozen candidate source,
plan, all 239 axiom audits, and 1832 examples. 30 audits are axiom-free;
20 of these are new. Zero sorryAx dependencies. All 467 candidate files
are preserved verbatim. The 848 Python tests and 31 theorem fingerprints
were previously replayed on this exact candidate.

Common-reduct Pi injectivity is accepted in the frozen calculus. General
Pi injectivity and raw confluence remain unproven. Typing uniqueness remains
conditional on explicit rigidity premises. Python implementation soundness
is unproven. Benchmark deterministic fields and reported medians were
verified; native execution and measurements were not independently repeated
here. The receipt is not cryptographic attestation.

PowerShell:
    py -3 verify_release_v086_validated.py
    py -3 verify_windows_evidence_v086.py
    py -3 -m unittest discover
    py -3 replay_dependent080.py
