# Independent builds, 2 December 2026

Two Lean developments were built from a clean clone on a Windows 11 desktop
(16 cores, 15.7 GB of memory), using Mathlib's prebuilt cache, with
`LEAN_NUM_THREADS=6`. The full log is `build_log_2026-12-02.txt`.

| Project | Revision | Toolchain | Jobs | Time | Result |
|---|---|---|---|---|---|
| [lsernau/grh-lean](https://github.com/lsernau/grh-lean), folder `grh-compact` | `72fead1` | Lean 4.35.0 | 9843 | 125 min | built, 0 errors |
| this repository, main project | `78b4629` | Lean 4.33.1 | 8863 | 20 min | built, 0 errors |
| this repository, main project, update | `65f54d7` | Lean 4.33.1 | 8865 | 2 min (incremental) | built, 0 errors |

A first attempt on the same machine with 16 parallel jobs ran out of memory
while reading Mathlib's `.olean` files. The second attempt, with six threads,
built both projects on the first try.

## Axioms

`grh-lean.axioms.txt` is the output of `lake env lean scripts/PrintAxioms.lean`
in `grh-compact`. Its five theorems are `riemannHypothesis`,
`riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`,
`LFunction_eq_zero_re` and `LFunction_eq_zero_re_of_isPrimitive`. Each depends
only on `propext`, `Classical.choice` and `Quot.sound`.

`liouville-energy-rh.axioms.txt` is the output of `lake env lean Axioms.lean`
in this repository at `78b4629`. It covers 120 theorems:

- 108 depend on exactly `propext`, `Classical.choice` and `Quot.sound`;
- 8 depend on a proper subset of them;
- 4 depend on no axiom.

No theorem depends on `sorryAx` or on any other axiom.

## Update to the latest revision

The same day the clone was updated to `65f54d7` and rebuilt. The rebuild
compiled `TwoGroupsAndReach`, `CocycleCriterion`, `DoubleStarRamsey` and the root
module, with 8865 jobs and 0 errors. `liouville-energy-rh.axioms.latest.txt` is
the output of `lake env lean Axioms.lean` at `65f54d7`. It covers 152 theorems:

- 129 depend on exactly `propext`, `Classical.choice` and `Quot.sound`;
- 19 depend on a proper subset of them;
- 4 depend on no axiom.

No theorem depends on `sorryAx` or on any other axiom. Every module of the main
project at `65f54d7` has now been built on this machine.

## What this build does not cover

- **The `corollaries/` project** (Lean 4.34.1) was not built here.
- **The two developments are independent.** `grh-lean` is Sernau's formal proof
  of the Riemann hypothesis and of the generalized Riemann hypothesis for
  Dirichlet L-functions. The paper of this repository cites it as an
  independent formal proof. The main project here does not import it.
