# SeedLean v0.8.7 — Parallel Reduction and Confluence Algebra
Candidate additive release. Predecessor: v0.8.6 validated reported Windows
native release (51 stages, 239 audits, 1832 formal examples, 30 axiom-free
audits, zero sorryAx dependencies). All 478 predecessor files are unchanged.

## The actual mathematical claim (Lean candidates pending native audit)
ClosedValues(e) means every value reachable by environment lookup is scoped
at depth zero. CheckedEnv implies ClosedValues. This is a sufficient
syntactic hypothesis; no normalization, acyclicity, or typing of arbitrary
terms is needed for the fragment. The formal relation BDStep is *precisely*
the compatible closure of beta and global delta, with all six congruence
positions. Natural recursion iota is not included; recursor constants are inert.

Par allows simultaneous reduction of subterms, including beta contraction
after parallel reduction of its binder annotation, body and argument.
Delta unfolds one declaration value, unchanged. Closed values make both
renaming and simultaneous substitution commute with parallel delta.
The proof chain is:
1. Par is reflexive; renaming, lifted pointwise parallel substitution and
   head substitution preserve Par under ClosedValues.
2. Complete development contracts only source redexes, not newly exposed
   redexes. Each parallel reduct reduces in parallel to the development of
   its source (triangle lemma), hence Par has the diamond property.
3. A generic strip lemma lifts diamond to reflexive-transitive confluence.
4. Every ordinary BDStep is parallel; every parallel step is serialized
   into ordinary beta–delta steps. Hence their reflexive-transitive closures
   coincide and beta–delta is confluent.
5. The equivalence closure BDConv coincides with BDJoin (Church–Rosser).
   Pi injectivity is internal to BDConv, not only full Conv. Sort levels
   are rigid, and Pi and Sort are disjoint for BDConv.
6. BDStep embeds into the frozen RawStep. The reverse is NOT established:
   raw iota is absent. Full Conv can use iota in either direction; the
   fragment theorem must not be promoted to full PiInjective, full
   SortRigid, full raw confluence or full subject reduction.

The previous unchecked open global counterexample remains in the fragment.
An open value (var 0) captures under lambda; two ordinary reduction paths
reach the distinct normal terms var 0 and sort 0. Unrestricted environment
beta–delta confluence therefore fails. This does not refute confluence
under ClosedValues. Omega and a recursive closed delta example also illustrate
that confluence does not imply termination.

50 named new formal theorem candidates; 136 new example declarations.
Total plan: 289 theorem audits, 1968 formal examples, 60 native stages.
No new axioms or alterations to core calculus. Native verification is
pending; Lean is not installed in the packaging environment.

## Python evidence
seedlean_parallel.py accepts scoped de Bruijn syntax and a bounded map of
closed global values with names prefixed by g. (opaque unmatched g. names
are allowed). This is a syntactic environment, not an admitted SeedLean
global environment. Primitive names may not be shadowed.
Develop mode compares direct de Bruijn development with a separate named
binder implementation. Triangle mode additionally enumerates all distinct
targets of one Par step and checks by independent named substitution that each
has the complete development as a one-step target. This is finite testing,
not a universal proof or Python refinement theorem. Resource overruns
abstain; no normalization or convertibility decision is attempted.
There are 66 cases, including seeds 101–109, overlapping/duplicating/erasing
redexes, capture, Pi, opaque globals, recursive delta and inert iota.
The benchmark separates complete development and finite outcome enumeration.
Full and compact checks are identical; compact drops output syntax, not
proof compression or a guaranteed reduction in peak memory.

## Windows PowerShell
Extract to seedlean_v087, preserve the previous folder.
    py -3 verify_release_v087.py
    py -3 -m unittest discover
    py -3 replay_dependent080.py
    py -3 parallel_audit.py check
    py -3 seedlean_parallel.py parallel_demo.json --compact

    $env:ELAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
    $Lean436 = (elan which lean).Trim()
    & $Lean436 --version

Run the fast proof probe first, using the exact previous compiled core:
    py -3 parallel_audit.py probe --lean-exe "$Lean436" --timeout 1800 --prior-state "$HOME\Projects\seedlean_v086\windows_rigidity_v086_state"

The probe checks 50 new theorem audits and produces no full native receipt.
If the prior core has been removed or has a different hash, skip the probe.
If the probe reports Lean errors, stop and retain its diagnostics.
Full native audit (resumable, longer local time allowed):
    py -3 parallel_audit.py native --lean-exe "$Lean436" --timeout 1800 --state windows_parallel_v087_state --receipt windows_parallel_v087.json

    py -3 parallel_audit.py receipt windows_parallel_v087.json
    py -3 benchmark_parallel087.py --repeats 3 | Out-File -Encoding utf8 windows_parallel_benchmark_v087.json
    py -3 verify_parallel_benchmark087.py windows_parallel_benchmark_v087.json

1800 seconds is a local runtime limit, not the AI token budget; maximum
7200 seconds. On timeout rerun the same command and state; do not change
checkpoint sources. A receipt is consistency evidence, not cryptographic
attestation. An ACCEPT only covers the precise statements audited; it
does not establish universal implementation soundness or external meaning.
