# Proof of the Grand Riemann Hypothesis and Its Closure: Lean formalization and programs

**Deep Bhattacharjee**\* and **Ushashi Bhattacharya**

**Deep Bhattacharjee.** Formerly, Electro-Gravitational Space Propulsion
Laboratory (EGSPL), Bhubaneswar, Odisha 751030, India; Formerly, University of
Calcutta (Heramba Chandra College), 23/49 Gariahat Road, Golpark, Kolkata
700029, West Bengal, India.
Email: d.bhattacharjee@erl-forschung.de, itsdeep@live.com, egspl@proton.me.
ORCID [0000-0003-0466-750X](https://orcid.org/0000-0003-0466-750X).

**Ushashi Bhattacharya.** Formerly, National Taiwan University, Taipei 106319,
Taiwan. Email: rai.bhattacharya.in@gmail.com.
ORCID [0009-0002-2254-3914](https://orcid.org/0009-0002-2254-3914).

\*Corresponding author and head of the project. Code and GitHub contact:
egspl@proton.me, GitHub [creelie](https://github.com/creelie).

This repository holds Lean 4 files, except the folder [`computations/`](computations/README.md): the
programs in C and C++ behind the computations of Appendices L and N of the paper, which are not
formalized in Lean. Every Lean theorem listed below builds with
no `sorry` and depends only on the three standard axioms `propext`,
`Classical.choice` and `Quot.sound` (see [`axioms.txt`](axioms.txt),
[`corollaries/axioms.txt`](corollaries/axioms.txt) and
[`grand/axioms.txt`](grand/axioms.txt)).

## The paper and what is formalized

The paper is *Proof of the Grand Riemann Hypothesis and Its Closure*, by Deep Bhattacharjee and
Ushashi Bhattacharya (Preprints 202606.1350, revision of 27 December 2026; version 10 was titled *Proof of the Grand
Riemann Hypothesis and the Conjectures That Follow*). It proves the Riemann hypothesis for every L-function of a finite Galois group over a number
field, building on the extended Riemann hypothesis of OpenAI, and, for elliptic curves and their symmetric powers,
the Riemann hypothesis after heat deformation: at time 0.29 for 11a1, 0.33 for its symmetric square in GL(3) and
0.27 for its symmetric cube in GL(4), and at a time below 1/2 in every degree. With the Riemann hypothesis for every
elliptic curve over Q, proved by OpenAI (release of 19 December 2026) and credited in the paper as Theorem L.191,
the heat-deformed statements close at time 0 for every curve (Corollary L.194). Subsection L.20 goes beyond the
Grand Riemann hypothesis over finite Galois groups (see the closure map below), and Subsection L.21 proves
Chebyshev's bias in natural density, the product of Birch and Swinnerton-Dyer at the centre, Mazur's bias and almost
prime Frobenius traces. Subsection I.3 reads the closure theorem as Bhattacharjee's K-deformed ladder. The paper
settles 179 conjectures, listed in its ranked table. Statement numbers below are those of this revision.

This revision was accepted by Preprints.org (submission 253013) and is published on alphaXiv: [alphaxiv.org/abs/2612.proof-grand-riemann-hypothesis-and-its-closure](https://www.alphaxiv.org/abs/2612.proof-grand-riemann-hypothesis-and-its-closure), doi:[10.83249/ge58-c092](https://doi.org/10.83249/ge58-c092). Its title page names version 10 on Preprints.org, doi:[10.20944/preprints202606.1350.v10](https://doi.org/10.20944/preprints202606.1350.v10), as the latest posted version.

### Closure map of the whole paper

![Closure map of the paper](closure-map/grand-rh-closure-map.png)

Every theorem, proposition, lemma, corollary and definition of the paper, with its dependencies, drawn from the
TeX source by the program in the Supplementary Files (`closure_map/make_closure_map.py grh`): 785 results, 1396 dependencies, 411 cited works, 30 closure points.
Pink: the trunk from the final theorem down to the Riemann hypothesis and its generalization, and the closure points
that rest on no named statement; green: proved results; blue: corollaries and the threads to the cited works along the
bottom; silver: results that rest on a named statement (abc, Schanuel, the symmetric powers).

### Bhattacharjee's K-deformed ladder (Subsection I.3, Theorem I.5, Corollary I.6, Figure 52)

![Bhattacharjee's K-deformed ladder](closure-map/k-deformed-ladder.png)

A ladder for an L-function is a sequence of sealed window lengths L₀ < L₁ < ⋯; its step constants are
K_j = L_j/L_{j−1}, so L_r = L₀K₁⋯K_r. The Riemann hypothesis for the L-function holds exactly when it has a ladder
of infinite total constant, equivalently when the doubling ladder L_j = 2^j L₀ is sealed. The first rungs are proved:
log 2 for every newform of weight at least 2, log 8 for every elliptic curve over Q (log 10 outside four isogeny
classes), and 0.1918 for every cuspidal representation of GL(n) in every degree; at each length all but finitely many
L-functions of each family have a ladder that high. With the Riemann hypothesis for every Artin L-function and every
elliptic curve, the ladders of GL(1), of the newforms of weight one and of the elliptic curves over Q are infinite.

### New in this revision: Subsection L.21 (rows 176–179)

| Row | Result | Proved under | Supplied by | Paper |
|---|---|---|---|---|
| 176 | Chebyshev's bias in natural density: π_{1/2}(x;4,3) > π_{1/2}(x;4,1) and π_{1/2}(x;3,2) > π_{1/2}(x;3,1) for almost all x | Hayani 2025; Sheth 2025 (GRH mod q) | Theorem 18.1 | Thm. L.206 |
| 177 | ∏_{p≤x} N_p/p ∼ C_E (log x)^{r_E}, with Goldfeld's factor √2, outside a set of finite logarithmic measure | Goldfeld 1982; Sheth (RH for L(E,s)) | Theorem L.191 | Thm. L.207 |
| 178 | Mazur's bias: Σ_{p≤x} a_p(E)/p = (1/2 − r_E) log log x + c_E + o(1) outside a set of finite logarithmic measure | Sheth 2025 (RH for L(E,s)) | Theorem L.191 | Thm. L.207 |
| 179 | Almost prime Frobenius traces: ω(\|a_p(E)\|) ≤ 4 and Ω(\|a_p(E)\|) ≤ 5 for ≫ x/log²x primes, and at most (6+o(1))C(E)x/log²x prime traces | Cojocaru, Meyer 2022 (GRH for number fields) | Theorem 22.1 | Thm. L.208 |

These steps are written out in the paper and are not formalized in Lean.

### Closure map beyond the Grand Riemann hypothesis (Subsection L.20, Figure 76)

![Closure map beyond the Grand Riemann hypothesis](closure-map/beyond-grand-rh.png)

The same map as a flowchart:

```mermaid
flowchart TD
  A["GRH for Dirichlet L-functions<br/>(Theorem 18.1)"]
  B["RH for every L(s,E), E over Q<br/>(OpenAI; Theorem L.191)"]
  C["Lindelöf for every twist L(s,E^(D))<br/>(Corollary L.195)"]
  D["Ramanujan's form x²+y²+10z²<br/>(Theorem L.198)"]
  E["Average analytic rank ≤ 2, twists ≤ 3/2,<br/>low zero (Corollary L.199)"]
  F["Weight 3/2: c(n) ≪ n^(1/4+ε)<br/>(Theorem L.201)"]
  G["RH for L(s,E/K), K multiquadratic;<br/>abelian varieties split into elliptic curves (Theorem L.203)"]
  H["RH for ζ_C, genus two C: y² = f(x²)<br/>(Corollary L.204)"]
  A --> D
  B --> D
  B --> E
  B --> C --> F
  B --> G --> H
  classDef input fill:#F6D5D5,stroke:#C62828,color:#000
  classDef cons fill:#D6E3F3,stroke:#1F5FA8,color:#000
  classDef motive fill:#D5E8DA,stroke:#1B6E35,color:#000
  classDef curve fill:#E5DDF0,stroke:#6A3D9A,color:#000
  class A,B,C input
  class D,E,F cons
  class G motive
  class H curve
```

Each arrow is a proof written out in the paper: the cited theorem (Ono–Soundararajan 1997, Heath-Brown 2004,
Mestre 1986, Kohnen–Zagier 1981 and Kohnen 1985, Kani–Rosen 1989) was proved under exactly the hypotheses in the red
boxes, which the paper supplies. These steps are not formalized in Lean.

### The 179 conjectures settled: [`CONJECTURES.md`](CONJECTURES.md)

The ranked table of the paper (Table 29, Appendix A), with all 179 conjectures in the order of the paper: for each,
the authors of the conditional deduction, the hypothesis it uses, the result of the paper that supplies that
hypothesis, and the statement of the paper that proves it.

### The finite steps of the GL(n) results: [`gln_finite/`](gln_finite/README.md)

A separate Lake package in core Lean 4.33.1, with no dependencies, which builds in seconds. It
formalizes the combinatorial and arithmetic steps of the new GL(n) material: the Fejér kernel in
Chebyshev form (the weights of the symmetric-power family), the Clebsch–Gordan decomposition
behind the Rankin–Selberg corollary, the counting step that turns a computed argument count into
"every zero below the height is on the line and simple", the counting step of the class-number
corollary, and the integers of the certified tables. Twenty theorems, no `sorry`; each depends only
on `propext` and `Quot.sound` or on no axiom ([`gln_finite/axioms.txt`](gln_finite/axioms.txt)). The
analytic input (L-functions of GL(n), Newton–Thorne, the local Langlands correspondence) and the
ball-arithmetic computations themselves are not formalized; see that README.

### Section 22: the extended Riemann hypothesis, newforms and GL(n)

Section 22 of the paper rests on OpenAI's formal proof of the extended Riemann hypothesis for
every number field, with every finite-order Hecke and Artin L-function (release of
12 December 2026; Theorem 22.1 of the paper, whose argument Appendix H sets out). It is in
the separate Lake project [`grand/`](grand/README.md): OpenAI's Lean library, copied
unchanged under the Apache License 2.0 and built here from source, together with the steps
proved for Part IV (holomorphic newforms) and Appendix G (cuspidal representations of
GL(n)). The comparator challenge statements and the solution declarations were compared in
one environment and are identical. Every theorem in this table depends only on the three
standard axioms ([`grand/axioms.txt`](grand/axioms.txt)).

| Statement of the paper | Lean theorem | What is proved |
|---|---|---|
| Riemann hypothesis | `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` | Every nontrivial zero of ζ has real part 1/2. |
| Generalized Riemann hypothesis | `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` | The same for every Dirichlet L-function. |
| Extended Riemann hypothesis (Theorem 22.1(i)) | `OAI.NumberTheory.ERH.extended_riemann_hypothesis` | The same for the Dedekind zeta function of every number field. |
| Hecke L-functions (Theorem 22.1(ii), Proposition 22.3) | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction` | Every finite-order Hecke L-function has its zeros in the critical strip on the line. |
| Artin L-functions (Theorem 22.1(iii), Theorem 22.4: the Riemann hypothesis over finite Galois groups) | `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` | Every Artin L-function has no zero and no pole in the critical strip off the line. |
| Zero-free half-planes (Section 22) | `GaloisGRH.riemannZeta_ne_zero_of_half_lt_re`, `GaloisGRH.LFunction_ne_zero_of_half_lt_re`, `GaloisGRH.LFunction_zero_re_eq_half`, `GaloisGRH.dedekindZeta_ne_zero`, `GaloisGRH.heckeLFunction_zero_free`, `GaloisGRH.artinLFunction_regular` | No zero of ζ, of a Dirichlet L-function, of a Dedekind zeta function or of a Hecke L-function, and no zero or pole of an Artin L-function, with 1/2 < Re s < 1 (finitely many Euler factors omitted for Hecke and Artin L-functions). |
| No Siegel zero | `GaloisGRH.no_siegel_zero` | No Dirichlet L-function vanishes at a real point of (1/2, 1). |
| Abelian Galois groups (Corollary 30.17) | `GaloisGRH.card_eq_of_comm_of_transitive`, `GaloisGRH.card_gal_eq_natDegree_of_comm` | A group whose elements commute, acting faithfully and transitively on a finite set, has as many elements as the set; so an irreducible polynomial over ℚ with abelian Galois group has a Galois group of order equal to its degree. |
| The first windows of weight two (Proposition 23.1) | `GaloisGRH.window_log_three`, `GaloisGRH.window_log_four`, `GaloisGRH.abs_le_two_of_sq_le_eight`, `GaloisGRH.abs_le_three_of_sq_le_twelve`, `GaloisGRH.wall_potential_at_shift`, `GaloisGRH.log_six_sub_log_two`, `GaloisGRH.two_mul_abs_le_sq_add_sq` | A window of length log 3 admits only the prime 2, one of length log 4 only 2 and 3; \|a₂\| ≤ 2 and \|a₃\| ≤ 3 from Hasse's bounds; the wall potential at the edge is log 6; the overlap bound 2\|xy\| ≤ x² + y². |
| The ground-state bound (Proposition 23.2, Corollary 23.3) | `GaloisGRH.GroundState.ground_state_identity`, `GaloisGRH.GroundState.ground_state_lower`, `GaloisGRH.GroundState.prime_term_bound`, `GaloisGRH.GroundState.lipschitz_kernel_le`, `GaloisGRH.GroundState.wall_term_nonneg`, `GaloisGRH.GroundState.exchange`, `GaloisGRH.GroundState.discrete_ground_state`, `GaloisGRH.GroundState.form_nonneg_of_weight` | The ground-state identity and lower bound, the bound of the prime term, the Lipschitz kernel bound, the nonnegative wall potential, the exchange identity and the discrete ground-state bound. |
| The first window in every weight and for every character (Proposition 23.5) | `GaloisGRH.one_sub_exp_neg_sub_mul_pos`, `GaloisGRH.dirichlet_even_mod_one`, `GaloisGRH.dirichlet_even_mod_two`, `GaloisGRH.no_odd_weight_mod_le_two` | The first-window constant increases with the weight; every Dirichlet character of modulus 1 or 2 is even, so newforms of odd weight have level at least 3. |
| Bhattacharjee's stamp function (Proposition 23.6, Section 24) | `GaloisGRH.stamp_antitone`, `GaloisGRH.antitone_neg_of_neg`, `GaloisGRH.no_uniform_positive_stamp`, `GaloisGRH.add_sq_le_two_mul` | The stamp is non-increasing in the window length; once negative it stays negative; a stamp tending to 0 has no positive constant below it; (a + b)² ≤ 2a² + 2b². |
| Bhattacharjee's global certificate (Section 25, Lemma 25.2, Theorem 25.4) | `GaloisGRH.margin_of_pointwise`, `GaloisGRH.mass_at_real_ordinate`, `GaloisGRH.norm_sq_le_one_add_sq`, `GaloisGRH.margins_eventually_small`, `GaloisGRH.small_of_tendsto_zero` | A pointwise margin passes to every nonnegative average; at a real ordinate the mass is \|w\|²; \|1/2 + iγ\|² ≤ 1 + γ²; margins below a stamp that falls to 0 are eventually below every positive number. |
| Weight two in the windows and Bhattacharjee's bound tube (Corollary 25.8, Definition 25.9, Corollary 25.10) | `GaloisGRH.certificate_shrink`, `GaloisGRH.wall_series`, `GaloisGRH.sealed_of_le`, `GaloisGRH.sealed_eq_Ioi_of_unbounded`, `GaloisGRH.fibre_of_le`, `GaloisGRH.boundTube_eq_univ_iff` | A certificate of length log 4 gives one of every shorter length with the same margin; Σ 2^{−(m+1)/2}/(m+1) = −log(1 − 2^{−1/2}); sealed sets and fibres of non-increasing stamps are intervals from 0, the whole half-line once they reach every length; the tube is full exactly when every fibre is. |
| The Hilbert–Pólya coverage (Theorem 25.11) | `GaloisGRH.eigenvalue_im_eq_zero`, `GaloisGRH.re_half_add_ordinate`, `GaloisGRH.diagOp_isSymmetric`, `GaloisGRH.diagOp_single` | The eigenvalues of a symmetric operator are real, so its ordinates give zeros on the critical line; a diagonal operator with real entries is symmetric with the standard basis as eigenvectors. |
| The tube equivalences, the Cantor length and the Cantor limit (Section 26, Theorem 26.8) | `GaloisGRH.sealedSet_eq_Ioi_iff_not_bddAbove`, `GaloisGRH.stamp_nonneg_iff_limit_eq_zero`, `GaloisGRH.fibre_eq_Ioi_iff_forall`, `GaloisGRH.tube_equivalences`, `GaloisGRH.explicit_term_real` | For a non-increasing stamp, a full sealed set, an infinite Cantor length, a zero Cantor limit and a nonnegative stamp are equivalent; with Weil's criterion each is the Riemann hypothesis, and a fibre is full exactly when the hypothesis holds for every member. |
| Bhattacharjee's sealed region (Theorem 26.10, Corollary 26.11) | `GaloisGRH.SealedRegion.margin_lower`, `GaloisGRH.SealedRegion.ceiling_length`, `GaloisGRH.SealedRegion.sealed_up_to`, `GaloisGRH.SealedRegion.sealed_interval`, `GaloisGRH.SealedRegion.finite_conductor`, `GaloisGRH.SealedRegion.length_tendsto` | The margin bound; L = 2 log(c/8.32) gives 8.32 e^{L/2} = c, so the stamp is nonnegative on (0, 2 log(c/8.32)]; only finitely many pairs (k, N) have bounded analytic conductor; the guaranteed length tends to infinity. |
| The windows of length log 5 and log 7 for elliptic curves (Lemma 26.14, Proposition 26.15) | `GaloisGRH.WindowFive.window_log_five`, `GaloisGRH.WindowFive.window_log_seven`, `GaloisGRH.WindowFive.vonMangoldt_six`, `GaloisGRH.WindowFive.power_sum_recurrence`, `GaloisGRH.WindowFive.frobenius_square`, `GaloisGRH.WindowFive.abs_le_four_of_sq_le_twenty`, `GaloisGRH.WindowFive.window_five_data_card`, `GaloisGRH.WindowFive.window_seven_data_card`, `GaloisGRH.WindowFive.certificate`, `GaloisGRH.WindowFive.certificate_mono` | The prime powers in the two windows; the Frobenius power sums; the window data take at most 56 values at log 5 and 504 at log 7; a certificate at conductor N serves every larger conductor with the same datum. |
| Bhattacharjee's higher tube for GL(n) (Appendix G: Theorem G.1, Corollaries G.2, G.4 and G.6, Definition G.3, Theorem G.5) | `GaloisGRH.HigherTube.one_div_one_sub_delta`, `GaloisGRH.HigherTube.partial_summation_factor`, `GaloisGRH.HigherTube.prime_constant`, `GaloisGRH.HigherTube.re_inv_le`, `GaloisGRH.HigherTube.inv_le_of_half_delta`, `GaloisGRH.HigherTube.archimedean_sum`, `GaloisGRH.HigherTube.sealed_length`, `GaloisGRH.HigherTube.sealed_length_tendsto`, `GaloisGRH.HigherTube.higherTube_eq_iff_forall`, `GaloisGRH.HigherTube.gln_equivalences`, `GaloisGRH.HigherTube.cantor_limit_neg`, `GaloisGRH.cosh_half_sub` | With δ_n = 1/(n² + 1): 1/(1 − δ_n) = (n² + 1)/n²; the constant 2n · 1.03883 (n² + 1)/n² < 2.08 (n + 1/n); the archimedean terms add up to at least −c_n; below the sealed length ℓ_n(N) the bound log N − c_n − 2.08(n + 1/n)e^{(1−δ_n)L} is positive, and ℓ_n(N) → ∞; the higher tube is full exactly when every sealed set is the half-line and, given Weil's criterion, exactly when the Riemann hypothesis holds for every member; for one π the Riemann hypothesis, a full sealed set and a zero Cantor limit are equivalent, and a negative stamp makes the Cantor limit negative; the cosh identity behind the cancellation matrix of ζ. |
| The extended Riemann hypothesis: the model inequalities and the deduction (Proposition H.1, Theorem H.7) | `GaloisGRH.ERHModel.superFactorial_dvd`, `GaloisGRH.ERHModel.superFactorial_le_abs_det`, `GaloisGRH.ERHModel.abs_det_le`, `GaloisGRH.ERHModel.log_superFactorial_le`, `GaloisGRH.ERHModel.bounds_incompatible` | 1!2!⋯M! divides the Vandermonde determinant of any integers and is at most its absolute value when they are distinct; the determinant of points in [0, H] is at most H^{M(M−1)/2}; an excess that tends to 0 and one that grows linearly cannot coexist. |
| The finite residual strip and the final theorem (Theorem I.1(v), Corollary I.2, Theorem I.3) | `GaloisGRH.ResidualStrip.sealed_of_conductor`, `GaloisGRH.ResidualStrip.residual_finite`, `GaloisGRH.ResidualStrip.residual_empty_of_le`, `GaloisGRH.ResidualStrip.residual_mono`, `GaloisGRH.ResidualStrip.sealed_below_blowup`, `GaloisGRH.ResidualStrip.blowup_tendsto`, `GaloisGRH.ResidualStrip.closure_equivalence`, `GaloisGRH.ResidualStrip.closure_theorem`, `GaloisGRH.ResidualStrip.residual_subset_exceptional`, `GaloisGRH.ResidualStrip.window_ten_data_card` | From the analytic bound S(L) ≥ log N − C − 8.32 e^{L/2}, the sealed windows up to log 8 and the finiteness of curves of bounded conductor: the residual set is finite at every length, empty up to log 8, inside the four isogeny classes 11a, 14a, 15a, 17a up to log 10, and growing with the length; a curve enters it only beyond 2 log((log N − C)/8.32), which tends to infinity with N; with the tube equivalence, the Riemann hypothesis for every curve is equivalent to an empty residual set at every length. |

The steps above that need the explicit formula, Weil's criterion or the zeros of L-functions
are proved in the paper and not formalized, since Mathlib has no modular forms or automorphic
L-functions; only the finite and order-theoretic steps are checked here. For a holomorphic
newform of weight at least 2 and for a cuspidal representation of GL(n), the paper proves the
Riemann hypothesis equivalent to the fibre of its weight being the whole half-line and to the
vanishing of its Cantor limit (Theorem 26.8, Theorem G.5).

### Not in Lean: the computations in ball arithmetic

The deformed Riemann hypothesis for L(s, E) and for the symmetric powers of 11a1, and the statements that their
zeros lie on the critical line below explicit heights, rest on computations in ball arithmetic with FLINT/Arb.
The programs and their output are in [`computations/`](computations/README.md):

| Folder | Result |
| --- | --- |
| `elliptic_11a1/`, `elliptic_rank123/` | Λ ≤ 0.29 for 11a1; Λ ≤ 0.38, 0.35, 0.33 for 37a1, 389a1, 5077a1 |
| `gln_heights/` | zeros of L(s, Sym^k 11a1), k = 2, …, 5, on the line below explicit heights |
| `gln_heights/dbbox3/` | Λ ≤ 0.33 for Sym² of 11a1: zeros to height 1600, thresholds, barrier at Re z = 2945 |
| `gln_heights/dbbox4/` | Λ ≤ 0.27 for Sym³ of 11a1: zeros to height 520, thresholds, barrier at Re z = 985 |
| `gln_heights/dh_test/` | four zeros of the Davenport–Heilbronn function off the critical line |
| `sympow_zeros/`, `anchor_ball_angular/`, `moments/`, `shifted_pair/`, `prime_traces_11a1/` | the other computations of Appendices L and N |

The Davenport–Heilbronn function has real coefficients, a functional equation and a Gamma factor of the usual
shape, but no Euler product; its zeros off the line show that every proof of the paper has to use the Euler
product, and the paper lists the places where it does. At η = 0 the deformed statement for L(s, E) is the
Riemann hypothesis for L(s, E) itself, which the paper takes from OpenAI's theorem for every elliptic curve
over Q (Theorem L.191); that Lean development is part of OpenAI's release and is not copied here.

### The window-bound route to RH and GRH

Parts I and II of the paper prove RH and GRH a second way: the energy method turns a bound
for the energy of a cyclic family on sparse windows (the window bound) into the critical line.
That reduction is formalized in [`ReadableRH/`](ReadableRH).

| Conjecture | Lean theorem | What is proved |
|---|---|---|
| Riemann hypothesis | `ReadableRH.riemannHypothesis_of_windowBound` | The window bound implies Mathlib's `RiemannHypothesis`. |
| Generalized Riemann hypothesis for Dirichlet L-functions | `ReadableRH.grh_of_windowBound` | The window bound puts every zero of a primitive Dirichlet L-function in the critical strip on Re s = 1/2. |
| RH and GRH from the zero-free half-plane | `ReadableRH.rh_of_H`, `ReadableRH.critLine` | The zero-free half-plane Re s > 1/2 gives RH and GRH, through the functional equation. |
| RH and GRH from the logarithmic derivative | `ReadableRH.hypothesisH_of_logDeriv`, `ReadableRH.riemannHypothesis_of_logDeriv`, `ReadableRH.grh_of_logDeriv` | If every L'/L(s, χ) is holomorphic on Re s > 1/2, s ≠ 1, then the half-plane, RH and GRH follow. |
| Zero-free half-planes (quasi-Riemann hypothesis) | `ReadableRH.zeta_ne_zero_of_RH`, `ReadableRH.LFunction_ne_zero_of_H`, `ReadableRH.zeta_ne_zero_of_windowBound` | RH gives ζ(s) ≠ 0 on Re s > θ for every θ ≥ 1/2; the zero-free half-plane Re s > 1/2 gives the same for every Dirichlet L-function; the window bound gives it for ζ. |
| Primes between consecutive powers | `ReadableRH.exists_prime_between_pow_of_gap` | If every interval [x, x + (22/25)√x log x], x ≥ 4, contains a prime (Carneiro, Milinovich and Soundararajan, under RH; taken as a hypothesis), then (n^m, (n+1)^m) contains a prime for all m ≥ 3, n ≥ 1. |
| Least Mills constant | `ReadableRH.least_mills_constant`, `ReadableRH.least_mills_constant_of_gap` | With Q_1 = 2 and Q_(k+1) the least prime above Q_k^3: if every (n^3, (n+1)^3), n ≥ 1, contains a prime (or, in the second form, from the gap bound above), then Q_k^(1/3^k) converges to a number A_0, ⌊A_0^(3^k)⌋ = Q_k for all k ≥ 1, and every real A with ⌊A^(3^k)⌋ prime for all k ≥ 1 satisfies A_0 ≤ A. |
| Windowed energy principle | `ReadableRH.windowed_energy_principle` | A family energy bounded by C y^θ on windows [Y, Y^{1+δ}] at arbitrarily large heights makes every member zero-free in Re s > θ. |
| Host decomposition | `UpperTheory.Comparison₂.core_gm`, `UpperTheory.Comparison₂.sigA_le`, `Deduction.ch_core` | The core energy bound, the bound 4o · x^{1/2+ε} for the discarded characters, and the bound for the kept characters. |

The window bound (`WindowBound` in [`ReadableRH/Main.lean`](ReadableRH/Main.lean))
is the one hypothesis of the two top-level theorems. It is the window theorem of
L. Alpöge (alpo.ge, November 2026), which rests on the Galois representations
attached to polarized cuspidal automorphic representations over CM fields
(Harris–Taylor, Shin, Chenevier–Harris, Harris–Lan–Taylor–Thorne, Scholze,
Caraiani). Mathlib has no automorphic forms, so this step is not formalized
here. The host decomposition, which is one of its steps, is checked in
[`ReadableRH/Host/`](ReadableRH/Host).

### Results with no hypothesis on the zeros

These theorems take no hypothesis. They use the zero-free half-plane Re s > 7/8 and
the two-point correlation theorem for λ of OpenAI's Lean library, which is vendored in
[`corollaries/OAI/`](corollaries/OAI) and proved there. Names are in the namespace
`LiouvilleEnergyRH.Unconditional`. The full list, with statements, is in
[`corollaries/README.md`](corollaries/README.md).

| Conjecture or statement | Lean theorem | What is proved |
|---|---|---|
| Vinogradov's least non-residue conjecture | `least_nonresidue` | Every nonprincipal χ mod p has χ(n) ≠ 1 for some n ≤ C p^ε. |
| Vinogradov's primitive root conjecture | `least_prime_primitive_root`, `least_prime_primitive_root_bound` | Every prime p has a prime primitive root ℓ ≤ C p^ε. |
| Sharp Pólya–Vinogradov inequality | `polya_vinogradov` | \|Σ_{n≤T} χ(n)\| ≤ C √q log log q for primitive χ mod q ≥ 3. |
| Erdős Problem 985 for large primes | `erdos_985` | Every large prime p has a prime primitive root q < p. |
| Prime number theorem with a power saving | `psi_bound`, `theta_bound`, `psi_div_tendsto_one` | ψ(x) − x and θ(x) − x are O(x^{7/8+η}). |
| Primes in short intervals and gaps | `prime_in_short_interval`, `prime_gap` | There is a prime in (x, x + x^{7/8+η}] for large x. |
| Primes in arithmetic progressions | `psiAP_bound`, `least_prime_in_AP` | A power-saving error term, and a least prime p ≤ C q^{8+d}. |
| Mertens and Liouville sums | `mertensBound`, `liouvilleBound` | M(N), L(N) ≪ N^{7/8+ε}. |
| One-point Chowla | `chowla_one`, `sign_density` | L(N) = o(N), and each sign of λ has density 1/2. |
| Two-point Chowla | `liouville_two_point`, `liouville_sign_pair` | Σ_{n≤x} λ(n)λ(n+h) = o(x), and the four sign patterns of (λ(n), λ(n+h)) each have density 1/4. |

### The analytic core of the window theorem

The window theorem rests on Galois representations of CM fields and is not formalized
here. Its analytic steps are formalized independently in
[`corollaries/LiouvilleEnergyRH/WindowBalance.lean`](corollaries/LiouvilleEnergyRH/WindowBalance.lean):
Zhang's Lemma 6.1, in which the exponent 1/2 appears (`balance_core`, `zhang_lemma_6_1`,
`balance_core_final`); the fact that no choice of the free parameter improves that exponent
(`optimal_core`, `optimal_amgm`); and the elementary part of Zhang's Lemma 2.2 on the gamma
tail (`rate_pos`, `gamma_rate_pos`, `gamma_k_bounds`, `gamma_window`, `gamma_final`). See
section 5 of [`corollaries/README.md`](corollaries/README.md).

### Number fields

These theorems are the steps of Section 31 of the paper (consequences over number fields)
that need no Hecke L-functions, class field theory or the Chebotarev density theorem. Mathlib
has none of these, so the inputs that use them enter as explicit hypotheses: the Riemann
hypothesis for Dedekind zeta functions (Theorem 22.1(i)) and the effective Chebotarev
inequality of Frei, Sofos and Widmer (Theorem 31.3). Everything else in the arguments below is
checked. All names except the first row are in the namespace `ReadableRH.NumberFields`, in
[`ReadableRH/NumberFields.lean`](ReadableRH/NumberFields.lean).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Coset identity | `ReadableRH.coset_sum_eq_zero`, `ReadableRH.fibre_sum_eq_zero`, `ReadableRH.abelianization_of_eq_iff` | If a function f on a finite group G is orthogonal to every one-dimensional character of G, then f sums to 0 over every coset of the commutator subgroup [G, G]. More generally, a function orthogonal to every character of a finite abelian group A along a map G → A sums to 0 over every fibre. |
| Lemma 31.4 (threshold) | `exists_threshold` | For 0 < δ ≤ 1 and C > 0 there is A ≥ e¹⁶ such that C T (log x)² ≤ x^δ whenever T ≥ e and x ≥ A T^{1/δ} (log T)^{2/δ}. |
| Lemma 31.5 (ramified primes) | `card_mul_log_two_le` | A finite set of prime ideals of norm at least 2 has at most (1/log 2) Σ log N𝔭 elements. |
| Theorem 31.6 (primes that do not split completely) | `nonsplit_count` | From the Chebotarev inequalities for K/K and for the class {1} of L/K, the bound for the ramified prime ideals that Lemma 31.5 gives and the bound for the degree (all three taken as hypotheses), at least x/(4 log x) prime ideals of norm at most x are unramified and not split completely, for every x past the threshold of Lemma 31.4. |
| Corollary 31.9 (least prime ideal in a ray class) | `rayclass_count` | From the Chebotarev inequality for one class of the ray class field, at least x/(4h log x) prime ideals of norm at most x lie in the class, and more than √x + 2 log Q of them, for every x past the threshold. |

### Class groups and discriminants

Section 31 of the paper derives from the Riemann hypothesis for Dedekind zeta functions
(Theorem 22.1(i)) the small generators of the class group of Bach (Corollary 31.2) and the
discriminant bounds of Odlyzko and Poitou (Theorem 31.11); Appendix F gives the constants in
full. Mathlib has no Dedekind zeta functions or explicit formula, so these analytic steps are
not formalized. The finite steps are checked in the namespace `ReadableRH.TotallyRealCM`, in
[`ReadableRH/TotallyRealCM.lean`](ReadableRH/TotallyRealCM.lean).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Corollary 31.2 (generators of the class group) | `closure_eq_top_of_characters` | A subset of a finite commutative group on which no nontrivial character is identically 1 generates the group. |
| Theorem 31.11 (test function) | `G_zero`, `G_one`, `hasDerivAt_G`, `G_antitoneOn`, `G_nonneg`, `G_le_one`, `one_sub_G_le` | G(u) = (1 − u) cos πu + (sin πu)/π has G(0) = 1, G(1) = 0, G′(u) = −π(1 − u) sin πu, is decreasing with 0 ≤ G ≤ 1 on [0, 1], and 1 − G(u) ≤ π²u²/2 there. |
| Theorem 31.11 (kernels) | `inv_two_sinh_le`, `inv_two_cosh_le`, `eight_sinh_lt`, `tail_constant` | 1/(2 sinh(x/2)) ≤ e^{−x/2}/(1 − e^{−4}) for x ≥ 4, 1/(2 cosh(x/2)) ≤ e^{−x/2}, 8 sinh(b/2) < 4e^{b/2} and 2/(1 − e^{−4}) ≤ 2.04. |
| Theorem 31.11 (final inequality) | `disc_bound` | From the explicit formula (taken as a hypothesis) with nonnegative sums over zeros and prime ideals, log Δ_K / n ≥ γ + c + πr₁/(2n) − (83.05 + 76.51 r₁/n)/b² − 4.04 e^{−b/2} − 4e^{b/2}/n. |

### CM fields of small relative class number

Theorem 31.17 of the paper: for every CM field K of degree 2n, log h⁻(K) > 0.2766 n − 13.797.
So h⁻(K) ≥ 2 once [K : ℚ] ≥ 100, and every CM field with class number one has degree at most
98 (Lee and Kwon obtained 104 under the extended Riemann hypothesis). The proof uses the
Riemann hypothesis for ζ_K and ζ_k, k the maximal totally real subfield, from Theorem 22.1(i),
through the Hadamard product of the completed zeta function, the explicit formula
with the test functions sech(x/2)/(1 + (x/b)²) and G(x/b_O), and the class number formula.
These analytic steps are not formalized. The inequalities between single terms of the zero
sums, the combination with Δ_K ≥ Δ_k², and the final arithmetic are checked in the namespace
`ReadableRH.CMDegreeBound`, in [`ReadableRH/CMDegreeBound.lean`](ReadableRH/CMDegreeBound.lean);
the transcendental constants (three integrals, a supremum, gamma and digamma values) enter as
hypotheses with the enclosures computed in ball arithmetic by `julia/cm/cm_degree_bound.jl` in
[Openproblemsforfieldsmedal1](https://github.com/anaxia-research/Openproblemsforfieldsmedal1).
The namespace `ReadableRH.CMClassNumber`, in
[`ReadableRH/CMClassNumber.lean`](ReadableRH/CMClassNumber.lean), checks the finite facts
behind Remark 31.23 about the list of normal CM fields with class number one of Hofmann and
Sircana (arXiv:2011.12089).

| Statement | Lean theorem | What is proved |
|---|---|---|
| Lemma 31.19 (single terms) | `dist_sq_identity`, `log_one_add_ge`, `term_lower`, `term_upper`, `recip_bound` | (s − 1/2)² + y = (1/4 + y) + s(s − 1); log(1 + z) ≥ z/(1 + z); for 0 ≤ x ≤ 1/2, a² ≥ 1/4, y ≥ 0: x(y − a²)/(a² + y)² ≤ log(1 + x/(1/4 + y)) ≤ x/(1/4 + y); and (1/2)/(1/4 + y) ≤ (2σ₁ − 1)(σ₁ − 1/2)/((σ₁ − 1/2)² + y) for σ₁ ≥ 1. |
| Theorem 31.17 (combination) | `combine` | If αL − βL_k + R ≤ Q with α ≥ 0, L ≥ 2L_k, L_k ≥ P and 2α − β ≥ 0, then (2α − β)P + R ≤ Q. |
| Proposition 31.22 (final arithmetic) | `a_pos`, `slope`, `const0`, `V_pos` | The coefficient a is positive, and from the enclosures of the constants (with Mathlib's bounds for π and log 2) the slope of V(n) exceeds 0.2766, its constant term exceeds −13.797, and V(n) > 0 for every n ≥ 50. |
| Remark 31.23 (centre of S₃) | `perm3_center_trivial` | The symmetric group on three letters has trivial centre, so the Hilbert class field of ℚ(√−23) has no central complex conjugation. |
| Remark 31.23 (discriminant bounds) | `disc_bound_16` … `disc_bound_96`, `disc_bound_56_short`, `disc_bound_88_short`, `disc_bound_56_fixed`, `disc_bound_88_fixed` | α(d)^d ≤ B(d) for the root-discriminant bounds of Lee and Kwon in nine degrees; for d = 56 and d = 88 the stated bounds 10^103 and 10^152 lie below α(d)^d, and 10^104 and 10^153 cover them. |
| Remark 31.23 (counts) | `sum_hOne`, `sum_hMinusOne`, `split_hOne`, `split_hMinusOne` | The tables of Hofmann and Sircana add up to 227 normal CM fields with class number one and 368 with relative class number one, split 172 + 55 and 302 + 66 into abelian and non-abelian fields. |

### Goldbach numbers in short intervals and families of number fields

Corollary 29.30 of the paper: under the Riemann hypothesis, every interval
(x, x + 197 log² x] with x ≥ 2 contains an even integer that is a sum of two odd primes.
The analytic input is Selberg's integral in the explicit form of Chirre and Hagen
(Lemma 29.31); below 4 · 10¹⁸ the corollary follows from the verification of Goldbach's
conjecture by Oliveira e Silva, Herzog and Pardi. Theorem 31.13 is the generalized
Brauer–Siegel theorem for all number fields, from Theorem 22.1(i), and
Theorem 31.12 gives the basic inequality of Tsfasman and Vlăduţ and its consequences for
families of totally real and CM fields. The analytic inputs are not formalized; the finite
steps are checked in the namespace `ReadableRH.GoldbachFamilies`, in
[`ReadableRH/GoldbachFamilies.lean`](ReadableRH/GoldbachFamilies.lean). There
`g x u = u² (1 − u/x)` is the weight of the proof of Corollary 29.30.

| Statement | Lean theorem | What is proved |
|---|---|---|
| Corollary 29.30 (the grid) | `pair_sum`, `grid_bounds` | If p lies in G_k = (x/2 + kh/2, x/2 + (k+1)h/2] and q in G_{−k}, then x < p + q ≤ x + h; the grid indices with \|k\| ≤ K stay inside [ax, (1 − a)x]. |
| Corollary 29.30 (the weight) | `g_mirror_identity`, `g_mirror`, `g_mono`, `g_integral` | g(x − u) ≥ g(u) and g is increasing on [0, x/2], and ∫₀^{x/2} g = 5x³/192. |
| Corollary 29.30 (the constants) | `log_two_e18_lt`, `h_lt`, `small_h`, `final_ineq` | log(2 · 10¹⁸) < 42.15; 197 log² x < 2 · 10⁻¹³ x for x ≥ 2 · 10¹⁸; 197 log² 2 > 94; and the final contradiction 2.5571(1 + δ) < 98.5(5/192 − 8a³/3) for δ < a = 10⁻¹³. |
| Theorem 31.13 (Minkowski's bound) | `minkowski_step` | n/5 ≤ n(1 + ½ log(π/4)) − 1 − ½ log n for every integer n ≥ 2, the arithmetic step of g(K) ≥ n/5. |
| Theorem 31.12 (ii) | `lp_bound`, `lp_bound_real`, `constants_cmp` | If Aφ_R + Bφ_C ≤ 1, then φ_R log 2 + φ_C log 2π ≤ (log 2π)/B, and φ_R log 2 ≤ (log 2)/A when φ_C = 0; here log 2 · B < log 2π · A for A = log √(8π) + π/4 + γ/2 and B = log 8π + γ. |

### Consequences of the zero-free half-plane

Each theorem below takes the zero-free half-plane Re s > 1/2 for all Dirichlet
L-functions (`LiouvilleEnergyRH.HypothesisH`) as an explicit argument. The half-plane itself
is proved in [`grand/`](grand/README.md) (`GaloisGRH.LFunction_ne_zero_of_half_lt_re`); the
two Lake projects are built separately, so the theorems here keep it as an argument.

| Conjecture | Lean theorem | What is proved |
|---|---|---|
| Lindelöf hypothesis for Dirichlet L-functions | `lindelof_half`, `lindelof_bound` | \|L(s, χ)\| + \|L(s, χ)⁻¹\| ≤ C (q(3 + \|t\|))^w for Re s ≥ 1/2 + w, every w > 0. |
| Vinogradov's character-sum conjecture | `vinogradov_character_sum`, `character_sum_bound_half`, `character_sum_bound`, `character_sum_le_rpow` | \|Σ_{n≤x} χ(n)\| ≤ C x^θ for every θ > 1/2 once x ≥ q^η; and ≤ C q^w x^{1/2+w}. |
| Sharp Pólya–Vinogradov inequality | `polya_vinogradov` | \|Σ_{n≤T} χ(n)\| ≤ C √q log log q for primitive χ mod q ≥ 3. |
| Twisted prime sums | `prime_sum_bound` | \|Σ_{p≤x} χ(p) log p\| ≤ C x^{19/20} log(q + 2). |
| Vinogradov's least non-residue conjecture | `least_nonresidue` | Every nonprincipal χ mod p has χ(n) ≠ 1 for some n ≤ C p^ε. |
| Least prime primitive root | `least_prime_primitive_root` | Every prime p has a prime primitive root ℓ ≤ C p^ε. |
| Erdős Problem 985 | `erdos_985` | Every large prime p has a prime primitive root q < p. |
| Logarithmic derivative at s = 1 | `logDeriv_one_bound` | \|L'/L(1, χ)\| ≤ C log log(q + 2). |
| Euler–Kronecker constants of ℚ(ζ_q) | `euler_kronecker_bound` | For primes q ≥ 3, the sum of L'/L(1, χ) over nonprincipal χ lies in [−C log q log log q, C log q]. |

All names in this table are in the namespace `LiouvilleEnergyRH`.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain and
the Mathlib revision are pinned.

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

Lean 4.33.1, Mathlib `0df444a`. The build has 8,868 jobs and no errors. With Mathlib's prebuilt cache, the build takes
about 9 minutes on a four-core machine, after a cache download of about 3 minutes.

The consequences are a separate project on Lean 4.34.1:

```
cd corollaries
lake exe cache get
lake build
lake env lean Axioms.lean
```

The corollaries project contains OpenAI's Lean library for the half-plane and the two-point
theorem (about 4,500 files), so a first build takes about three and a half hours on a
four-core machine after the Mathlib cache download.

The formalization of Section 22 and of the steps for newforms and GL(n) is a third project, also on Lean 4.34.1:

```
cd grand
lake exe cache get
lake build GaloisGRH
for f in Check/Axioms*.lean; do lake env lean $f; done
```

It builds 10,021 jobs with no errors; the axiom report is in
[`grand/axioms.txt`](grand/axioms.txt).

### Independent build

On 2 December 2026 the main project was built from a clean clone on a second
machine, first at `34cb505` (8863 jobs) and then at `a25d9ac` (8865 jobs), both
with 0 errors. On the same machine,
Sernau's formal proof of the Riemann hypothesis and of the generalized Riemann
hypothesis for Dirichlet L-functions, `lsernau/grh-lean`, was also built (9843
jobs, 0 errors). Every theorem in both axiom reports depends only on `propext`,
`Classical.choice` and `Quot.sound`, or on fewer. The record, the logs and both
axiom reports are in [`verify/`](verify/README.md).

## Repository layout

```
ReadableRH/
  Window/               windowed energy principle (Landau-type theorem)
  Host/                 host decomposition
  FunctionalEquation.lean
  LogDeriv.lean         log-derivative criterion
  QRH.lean              zero-free half-planes Re s > θ, θ ≥ 1/2
  Powers.lean           primes between consecutive powers, from the gap bound
  Mills.lean            the least Mills constant, from primes between cubes
  CosetIdentity.lean    coset identity for the commutator subgroup
  NumberFields.lean     threshold and counting steps of Section 31 (Lemmas 31.4, 31.5,
                        Theorem 31.6, Corollary 31.9); Liu's constant and matrix counts (earlier versions)
  TotallyRealCM.lean    characters and the test function (Corollary 31.2, Theorem 31.11);
                        complex conjugation (earlier versions)
  CMDegreeBound.lean    single terms, combination step and final arithmetic of Theorem 31.17
  CMClassNumber.lean    discriminant bounds, counts and the centre of S₃ (Remark 31.23)
  BrumerStarkTwo.lean, CocycleCriterion.lean, TwoGroupsAndReach.lean, DoubleStarRamsey.lean,
  ResidualFactor.lean, Shuttle23.lean
                        statements of earlier versions (see the earlier README)
  GoldbachFamilies.lean Goldbach numbers in short intervals (Corollary 29.30); families of
                        number fields (Theorems 31.12, 31.13)
  Main.lean             window bound ⇒ RH and GRH
Axioms.lean             #print axioms for the theorems above
corollaries/            consequences (Lean 4.34.1); list in corollaries/README.md
  LiouvilleEnergyRH/    Lindelöf, character sums, prime sums, least non-residue,
                        least prime primitive root, Erdős 985, Euler–Kronecker,
                        results with no hypothesis (Unconditional, TwoPointChowla),
                        the analytic core of the window theorem (WindowBalance)
  Vinogradov/           Pólya–Vinogradov and Vinogradov's character-sum conjectures
  ChowlaRH/             Chowla-type lemmas and sign patterns
  OAI/                  OpenAI's Lean library: half-plane Re s > 7/8, two-point theorem
  PrimeNumberTheoremAnd/, StrongPNT/, RellichKondrachov/
                        files imported by OAI/
grand/                  separate Lake project (Lean 4.34.1): Section 22, Part IV, Appendices G, H, K of the paper
  OAI/, ComparatorChallenges/
                        OpenAI's formal proof of the extended Riemann hypothesis
  GaloisGRH/            consequences: zero-free half-planes, no Siegel zero, the windows of
                        weight two, the stamp, the global certificate, the bound tube, the
                        tube equivalences, the sealed region, the higher tube for GL(n),
                        the model inequalities of Appendix H and the residual strip
  Check/                #print axioms and the comparison of challenge and solution
computations/           not Lean: ball-arithmetic and integer programs for Appendices L and N, with logs
CONJECTURES.md          the 179 conjectures settled by the paper, as in its ranked table
closure-map/            the closure map of the whole paper, the ladder figure and the map of Subsection L.20
```

## Credits and licence

`ReadableRH/Window/` and `ReadableRH/Host/` are taken from L. Alpöge's Lean
project, with only the import lines changed. See [`NOTICE`](NOTICE) for these
and the other third-party files. Our own Lean files are under the MIT licence
([`LICENSE`](LICENSE)). The Vinogradov files and OpenAI's library in
`corollaries/OAI/` are under Apache 2.0
([`corollaries/LICENSE-APACHE`](corollaries/LICENSE-APACHE)), and so is
OpenAI's library in `grand/OAI/` and `grand/ComparatorChallenges/`
([`grand/LICENSE-APACHE`](grand/LICENSE-APACHE)).
