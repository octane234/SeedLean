# SeedLean v0.8 — native proof hotfix (candidate)

The original v0.8 ZIP is preserved. Windows regression evidence: 595 tests
passed in 158.228 s; independent scope audit and historical evidence
consistency returned ACCEPT. The first v0.8 native attempt correctly
failed closed. Its audit listed 22 new declarations without sorryAx, but
the final exact_admission_sound proof failed in the none case and
exact_extension_sound inherited sorryAx. Completion markers alone do not
constitute successful native admission.

This patch changes only the proof body of exact_admission_sound, using
Lean's proof-dependent Option.get directly:
```lean
  change (exactAdmission e fuel n d).isSome = true at h
  exact ((exactAdmission e fuel n d).get h).valid
```
The Boolean success premise is definitionally the isSome proof required by
Option.get. Its value already contains the Admissible proof. No case
splitting, unchecked extraction, normalization change, axiom, or weakened
audit is used. exact_extension_sound and the 23 other theorem statements
and proof bodies are unchanged. This is a correction candidate pending
native Lean 4.36.0 on Windows. No new native ACCEPT receipt has been issued.

All Python code, old tests, certificate bytes, old receipts, manifests of
the hotfix baseline and its 192 inherited files remain unchanged. Regenerated
combined Lean source, control report, contract and v0.8 top-level release
manifest reflect the changed proof body. Prepatch benchmark and regression
reports are historical; new regression report is separate.

Run inside the extracted seedlean_v080_formalfix folder:
```powershell
py -3 verify_release_v080.py
$env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
$Lean436 = (elan which lean).Trim()
py -3 dependent_audit.py native --lean-exe "$Lean436" --timeout 420 --receipt windows_dependent_v080_formalfix.json
```
The wrapper regenerates the corrected source and still requires success,
all 51 ordered theorem audits, all 338 example obligations via compilation,
all four completion markers, allowed axioms only and no diagnostics. Do not
treat marker output or a sorryAx-dependent theorem as acceptance.
Universal Python implementation soundness remains unproven. No change to
the actual inference, replay, or mathematical certificate rules.
