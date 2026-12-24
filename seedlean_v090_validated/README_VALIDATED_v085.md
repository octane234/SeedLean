# SeedLean v0.8.5 — Validated reported Windows native release

The uploaded Windows receipt passed independent consistency verification
against the exact corrected 44-stage plan. The 175 prior formal audits
and 27 new theorem audits are present, as are 1,606 prior and 120 new
examples. Total: 202 audits, 1,726 formal examples, 10 axiom-free
theorems, zero sorryAx dependencies. The first hotfix fixed three
constructor-case branches; the second hotfix fixed the last delta
fixture's argument list. All 435 files in the final fixture-hotfix
archive are preserved byte-for-byte.

Typing regularity is ACCEPT_IN_FROZEN_CALCULUS. In particular, a
HasType judgment in a checked environment and well-formed context
implies a formation judgment for the result type, without assuming
Pi injectivity. The generalization is in the exact frozen formal
calculus, not a verified correctness claim about Python. Inversion is
up to conversion, not injectivity of constructors of conversion itself.
Root delta preservation is checked; the general root beta theorem from
a typing judgment still requires PiInjective as an explicit hypothesis.

## Verification in PowerShell

    py -3 verify_release_v085_validated.py
    py -3 verify_windows_evidence_v085.py
    py -3 audit_windows_evidence_controls_v085.py
    py -3 -m unittest discover
    py -3 replay_dependent080.py

These commands verify archived evidence consistency, all lineage hashes
and Python tests. They do not rerun Lean. For native rerun in a fresh
state, use inversion_audit_fixture_hotfix085.py native with Lean 4.36.0
and a new state and receipt path. See README_FIXTURE_HOTFIX_v085.md.

## Evidence limits

The native receipt contains the reported Windows Lean version and
compiled-core hash, stage source/log digests, audit maps, and timings.
Its consistency was verified independently, but it is not cryptographic
attestation that Lean was executed, and the packaging environment did
not rerun native Lean. Both the Linux and Windows benchmark deterministic
fields and reported trial medians were checked; the timings and peak
allocations were not independently remeasured. Compact output is a
serialization saving, not proof compression or a guaranteed memory
saving. The 31 prior theorem fingerprints replayed identically;
2 exact closures were supported and 29 abstained as before.

The receipt does not establish Pi injectivity, unrestricted raw subject
reduction, confluence, normalization, Python implementation soundness, or
external meaning. Those remain explicitly unproven/unverified.
