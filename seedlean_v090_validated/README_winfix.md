# SeedLean v0.7.2 — Windows cleanup hotfix (separate derivative)
The original v0.7.2 ZIP and its 169 inherited files are unchanged. This
derivative has the same 0.7.2 certificate and CLI protocols. It is not v0.8.

Windows Python 3.14.3 regression evidence: 540 tests ran, 7 errors;
the terminal traceback showed PermissionError [WinError 32] trying to remove
proof.db while an expected rejection was being unwound. Linux reproduced
an open deleted proof.db handle while the rejection traceback was alive.

Fix: explicit lifetime management for the two replay SELECT cursors
(including the occurrence generator), source rendering iteration, decoder
iteration, and one-row index queries. Do not ignore cleanup errors, retry
acceptance, weaken tests, or change proof obligations. The only changed
executable from the original release is seedlean_refine_stream.py. The
original manifest is retained as SHA256SUMS_v072_original.txt; the derived
SHA256SUMS_v072.txt reflects this hotfix, four added evidence/test files,
and the unchanged inherited payloads.

Original source SHA-256:
deee46f3216c39a3f0372eed7de3d24bef6744852545651406ae8626001aa971
Patched source SHA-256:
cf10b19914d67fe3bcde956364c431be939a5f6170eda0f6aeeab79b52fc0b38

Linux Python 3.12.16: 544 tests passed (540 original + 4 new). Two of the
new tests fail against the original implementation on Linux by detecting
retained open file descriptors on rejection/abstention. The new tests
preserve live tracebacks on rejection, budget exhaustion and source
generation failure; a duplicate term tests input-reader cleanup. The
original exact native-source tests and 31 theorem fingerprint checks
passed. These are implementation tests, not a formal soundness proof.
Native Lean and Windows validation of this hotfix remain to be performed;
old receipts and benchmark results are historical, not new hotfix receipts.

## Windows
Extract to a separate Projects directory named seedlean_v072_winfix.
Run from that directory:
```powershell
py -3 verify_release_v072.py
py -3 -m unittest -v test_winfix_cleanup
py -3 -m unittest -v
py -3 seedlean_refine_stream.py verify arithmetic.sld arithmetic_refinement.srx --dual
```
Expected: 544 regression tests OK.
See README_v072.md for the unchanged native CLI and additional commands.
Use fresh receipt filenames for native checks.
