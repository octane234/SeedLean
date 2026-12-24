# SeedLean v0.8.1 — Native-validated release

This is a distinct validated derivative of the original v0.8.1 package.
All 225 inherited validated v0.8 files remain byte-identical, including
the earlier 192 hotfix and 169 frozen files. Earlier ZIPs are unchanged.
The original README and candidate records are historical where they discuss
pending native verification. This README and the validated contract supersede
that pending status, not any mathematical boundaries.

## Correction and evidence

The first Windows native audit displayed all 28 new axiom reports and
completion markers but was not accepted by the strict warning gate.
The corrected source replaces seven whole-word deprecated if_true/if_false
references with ite_true/ite_false. The native gate, mathematical obligations and
all Python kernel/checker rules are unchanged. Corrected combined source:
266527 bytes, SHA-256 ecb66f8a594f2eb28de25bc477f291fe59f86fad0d804eb8c3a313dd4965415c.

The uploaded successful native receipt and Windows benchmark are archived
byte-for-byte. The benchmark is UTF-16 encoded by Windows PowerShell Tee-Object;
the verifier parses the original byte stream without modifying it.

- Windows Lean 4.36.0: ACCEPT, 51 baseline plus 28 new theorem audits,
  338 baseline plus 204 new formal examples, 47.52032070001587 s.
- All 79 audit names and six completion markers match; no sorryAx, diagnostic
  errors or warnings; all baseline axiom dependency sets preserved.
  Six audited theorems have no axioms (none of the new 28 are axiom-free).
  Allowed standard axiom dependencies are propext, Quot.sound, Classical.choice.
- Source identity, stdout/stderr digests, ordered logs and axiom map
  independently match the uploaded receipt. Receipt consistency does
  not independently attest native execution; the receipt is unsigned.
- Windows 643-test regression suite passed in 138.595 s as shown in
  the user's screenshot. Final corrected package Linux suite: 643/643
  in 29.604 s; all 31 theorem fingerprint closures replayed again.
- All eight deterministic benchmark fields per workload independently
  regenerated (24 comparisons), including report sizes and logical
  work. Trial medians and process memory value consistency checked.
  Windows timing and memory measurements were not independently repeated.
- Thirteen standalone negative evidence controls rejected altered receipt
  fields, transcripts, diagnostic warnings, benchmark counters, medians
  and inconsistent process memory values. These are not additional
  unittest regressions.

## Largest workload, Windows versus Linux

Both reports reproduce 34076 bytes full and 520 bytes compact. The
Windows request is 4659 bytes and mapped pair 33529 bytes. Full and compact
are not interchangeable standalone proof files: compact requires original
request and verifier. Windows two-trial median full/compact runtime:
113.670/112.716 ms. Traced peak: 244530/198374 B (18.9% smaller).
Process peak: 25714688/25673728 B, near equal, including interpreter,
imports and allocator. Linux two-trial medians are in
context_benchmark_v081.json; do not attribute OS/Python timing differences
to the mathematical algorithm. Native Lean timing is a separate workload.

## Windows PowerShell (inside seedlean_v081_validated)

    py -3 verify_release_v081.py
    py -3 verify_windows_evidence_v081.py
    py -3 audit_windows_evidence_controls_v081.py

Receipt and benchmark consistency must both show ACCEPT. The unchanged
context_audit.py check reports UNVERIFIED for a fresh native run it did
not perform; historical native ACCEPT is reported by the evidence checker.
A new native run is optional, with a fresh receipt name:

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    py -3 context_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_context_v081_validated_fresh.json

## Mathematical limits

The specific 28 new theorem statements passed Lean checking. They include
older-tail context weakening, scoped simultaneous maps, lift cancellation,
head-variable beta preservation, and soundness of the restricted typed
map/context and beta checks. They do NOT constitute a general typed
substitution or arbitrary context-renaming theorem. Map checking requires
target rechecking; the local app/conv transport rules require explicit
commutation/conversion premises. Universal Python correspondence,
general dependent kernel soundness, type regularity, subject reduction,
normalization, consistency and external meaning remain unproven or
unverified as specified in README_v081.md.
