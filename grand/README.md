# The Grand Riemann Hypothesis: Lean formalization

This directory is a separate Lake project (Lean v4.34.1, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`). It holds Lean 4 files only. Every
theorem listed below builds with no `sorry` and depends only on the three
standard axioms `propext`, `Classical.choice` and `Quot.sound` (see
[`axioms.txt`](axioms.txt)).

## The cited theorem

[`OAI/`](OAI) and [`ComparatorChallenges/`](ComparatorChallenges) are the Lean
library of OpenAI's preprint *The extended Riemann hypothesis for Dedekind zeta
functions* (release of 12 December 2026), copied unchanged from directory
`lean/` of https://github.com/openai/math at commit `0a7d702`, restricted to
the import closure of the solution (1,083 files). They are under the Apache
License 2.0 ([`LICENSE-APACHE`](LICENSE-APACHE)). The comparator challenge
statements and the solution declarations were compared in one environment and
are identical.

| Conjecture | Lean theorem | What is proved |
|---|---|---|
| Riemann hypothesis | `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` | Every nontrivial zero of ζ has real part 1/2. |
| Generalized Riemann hypothesis | `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` | The same for every Dirichlet L-function. |
| Extended Riemann hypothesis | `OAI.NumberTheory.ERH.extended_riemann_hypothesis` | The same for the Dedekind zeta function of every number field. |
| Hecke L-functions | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction` | Every finite-order Hecke L-function has its zeros in the strip on the line. |
| Artin L-functions | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` | Every Artin L-function has no zero and no pole in the strip off the line. |

## Consequences proved here

Files [`GaloisGRH/Consequences.lean`](GaloisGRH/Consequences.lean),
[`GaloisGRH/WeightTwo.lean`](GaloisGRH/WeightTwo.lean) and
[`GaloisGRH/Windows.lean`](GaloisGRH/Windows.lean), namespace `GaloisGRH`.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Zero-free half-plane for ζ | `riemannZeta_ne_zero_of_half_lt_re` | ζ(s) ≠ 0 for re s > 1/2. |
| Zero-free half-plane for Dirichlet L-functions | `LFunction_ne_zero_of_half_lt_re_of_primitive`, `LFunction_ne_zero_of_half_lt_re` | L(s, χ) ≠ 0 for re s > 1/2, for primitive and for all χ. |
| Zeros on the line | `LFunction_zero_re_eq_half` | Every zero of L(s, χ) with 0 < re s < 1 has re s = 1/2. |
| Dedekind zeta functions | `dedekindZeta_ne_zero` | No zero with 1/2 < re s < 1, for every number field. |
| Hecke L-functions | `heckeLFunction_zero_free` | No zero with 1/2 < re s < 1, after omitting finitely many Euler factors. |
| Artin L-functions | `artinLFunction_regular` | No zero and no pole with 1/2 < re s < 1, after omitting finitely many Euler factors. |
| No Siegel zero | `no_siegel_zero` | No Dirichlet L-function vanishes at a real point of (1/2, 1). |
| Parity step for weight two | `sq_ne_mul_prime_pow_odd` | a² ≠ c·p^k for a ≠ 0, k odd and p not dividing c. |
| Each Frobenius map serves one prime | `gaussian_eq_of_norm_sub_eq_zero` | Two Gaussian integers whose difference has norm 0 are equal. |
| Speed of the prime transport | `sato_tate_mean_sin`, `cm_mean_sin` | The Sato–Tate mean of sin θ is 8/(3π); the uniform mean on [0, π] is 2/π. |
| The transport stays on its line | `sato_tate_mean_cos` | The Sato–Tate mean of cos θ is 0. |
| Hodge pieces on the powers of y² = x³ − x | `hodge_pieces_sum` | Σ_{a+b=2p} C(n,a)C(n,b) = C(2n,2p). |
| The cancellation matrix has one negative direction | `cosh_half_sub` | cosh((x − y)/2) = cosh(x/2) cosh(y/2) − sinh(x/2) sinh(y/2). |
| The window of length 1.6 | `log_four_lt`, `lt_log_five`, `window_prime_powers` | log 4 < 1.6 < log 5; the prime powers n with log n < 1.6 are exactly 2, 3 and 4. |
| Abelian Galois groups act regularly | `card_eq_of_comm_of_transitive`, `card_gal_eq_natDegree_of_comm` | A faithful transitive action of a group whose elements commute has trivial stabilizers; an irreducible polynomial over ℚ with abelian Galois group has a Galois group of order equal to its degree. |

## Building

```
cd grand
lake exe cache get
lake build GaloisGRH
lake env lean Check/Axioms.lean
lake env lean Check/AxiomsCons.lean
lake env lean Check/AxiomsW2.lean
lake env lean Check/AxiomsWin.lean
```

The library builds 10,007 jobs with no errors. The four `Check/` files print
the axioms of every theorem above; the output is in [`axioms.txt`](axioms.txt).
[`Check/Compare.lean`](Check/Compare.lean) compares the comparator challenge
statements with the solution declarations.
