# `gln_finite`: the finite and combinatorial steps of the GL(n) results (core Lean 4)

A separate Lake package with **no dependencies** (Lean 4.33.1 core only, no Mathlib). It builds
in a few seconds:

```
cd gln_finite
lake build
lake env lean Axioms.lean      # prints the axioms of every theorem below (output: axioms.txt)
```

Every theorem builds with no `sorry`. Each depends only on `propext` and `Quot.sound`, or on no
axiom at all (`axioms.txt`); none uses `Classical.choice`.

The paper is *The Riemann Hypothesis for GL(n) under Deformation* (formerly *Proof of the Riemann Hypothesis for
η-Deformed L-Functions in GL(n)*). Statement names below are those of the current version.

| Statement of the paper | Lean theorem | What is proved |
|---|---|---|
| Lemma "The Fejér kernel in Chebyshev form" (Appendix L, symmetric-power family) | `GLnFinite.Fejer.c_of_le`, `c_last`, `c_of_ge`, `c_pos`, `telescope`, `coeff_identity`, `massSum_eq`, `weight_form_small` | With everything scaled by M: c_{M,k} = 2/M for k ≤ M−2, c_{M,M−1} = 1/M, c_{M,k} = 0 for k ≥ M, all positive below M; the coefficient of e^{imθ} in Σ_k c_{M,k} U_k equals max(1−\|m\|/M, 0) (telescoping, every M and m); Σ_k c_{M,k}(k+1) = M; and the weight form with U_k as explicit weight lists, checked for 2 ≤ M ≤ 9, \|m\| ≤ 11. |
| Proposition "The Clebsch–Gordan matrix", Corollary "Rankin–Selberg products of symmetric powers" | `GLnFinite.ClebschGordan.cg_used`, `cg_upto8`, `degree_identity`, `conductor_identity` | The weights of Sym^a ⊗ Sym^b equal, as a multiset, those of ⊕_{j≤b} Sym^{a+b−2j}, for every a ≥ b with a + b ≤ 5 (the cases of the corollary) and a + b ≤ 8; for all a ≥ b, (a+1)(b+1) = Σ_j (a+b−2j+1) (degrees) and a(b+1) = Σ_j (a+b−2j) (conductor exponents at a prime of multiplicative reduction). |
| The counting step of every zero computation (Propositions on zeros in ball arithmetic; Theorem "Higher heights in degrees three to six") | `GLnFinite.Count.count_closes` (with `length_le_sum`, `all_one_of_sum_eq_length`) | If n zeros of odd order are found on the line, every other zero below the height has total multiplicity `others`, the central order r₀ is at least r, and the argument count 2(Σ multiplicities + others) + r₀ equals 2n + r, then others = 0, r₀ = r and every zero found is simple. |
| Corollary "Class numbers prime to 5" | `GLnFinite.ClassNumber.markov`, `proportion` | For sizes #Cl(K)[5] each equal to 1 or at least 5: four times the number with 5 \| h_K is at most Σ(#Cl(K)[5] − 1); so an average at most 2 + δ gives a proportion at most (1+δ)/4 of fields with 5 \| h_K. |
| Tables of the zero propositions | `GLnFinite.Tables.elliptic_rows_close`, `sym_rows_close`, `eight_curves_total` | For every row of the two tables, the integer in the computed ball of the argument count is 2n + r, so `count_closes` applies; and the eight further curves have 342 638 zeros in all. |

## What is not formalized

- **The analytic input.** L-functions of elliptic curves and of GL(n), their functional
  equations, Newton–Thorne's automorphy of symmetric powers, the local Langlands correspondence
  and the explicit formula are not in Lean or Mathlib. The Lean theorems above are the
  combinatorial and arithmetic steps that sit on top of them. For example, `ClebschGordan` checks
  the decomposition of weights, not the identity of L-functions, which needs local–global
  compatibility.
- **The computations.** The zero counts (`computations/sympow_zeros`, `computations/gln_heights`)
  are proofs in ball arithmetic (FLINT/Arb). Their correctness rests on the programs and on
  FLINT, not on a Lean kernel check. `Tables` only records that the integers they produce close
  the count.
- **The conditional consequences** of the abc, Schanuel and five-torsion manuscripts (except the
  counting step of the class-number corollary) and the conjectures of the ranked table, which
  need real analysis and transcendence theory beyond what this package states.
- **The Riemann hypothesis for L(s, E) or for GL(n), n ≥ 2.** It is not proved, here or in the
  paper. Each computation proves it below one height for one L-function.
