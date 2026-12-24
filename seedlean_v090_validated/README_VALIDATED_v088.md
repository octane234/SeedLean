# SeedLean v0.8.8 — validated reported Windows native release
The uploaded 71-stage native receipt and proof probe were independently
checked for consistency against the corrected source, audit plan and logs.
All 324 theorem audits and 2143 examples are accounted for (75 axiom-free
theorems, 17 new; zero sorryAx dependencies). 912 Python tests and 31
fingerprints passed previously on the exact namespace hotfix preserved here.
All 572 namespace-hotfix archive members are retained byte-for-byte.
The original namespace failure remains documented. The reported sum of
successful native stage durations was 575.9571588013787 seconds.

In the frozen declarative calculus, full beta-delta-iota raw confluence,
Church-Rosser, Pi injectivity and sort rigidity now hold for closed global
values (including checked environments). Typing uniqueness up to conversion
holds for checked environments; root-beta preservation holds for checked
environments and well-formed contexts. General raw subject reduction, Python
implementation soundness, normalization and external meaning remain outside
the accepted claims. The unchecked open-delta counterexample is retained.
Native execution was not independently repeated here, and receipt consistency
is not a cryptographic attestation. Local benchmark deterministic consistency
passed; a separate v0.8.8 Windows benchmark was not supplied.

PowerShell:
    py -3 verify_release_v088_validated.py
    py -3 verify_windows_evidence_v088.py
    py -3 -m unittest discover
    py -3 replay_dependent080.py
