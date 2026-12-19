# Computations for elliptic curves (not Lean)

This folder is the one part of the repository that is **not** a Lean formalization. It holds the
programs and their output behind the computational statements of Appendices L and N of the paper
*Proof of the Riemann Hypothesis for η-Deformed L-Functions in GL(n)* (Preprints 202606.1350,
version 10). They are the same files as the paper's Supplementary Files S20 and S21.

The programs are written in C and C++. They use ball (interval) arithmetic from FLINT 3 / Arb, in
which every number is an enclosure and every rounding error is carried, and exact integer
arithmetic. Their correctness rests on the programs and on FLINT and PARI/GP, **not** on a Lean
kernel check. Mathlib has no modular forms or L-functions of elliptic curves, so these statements
cannot be stated in Lean today.

| Folder | Statement of the paper | What the computation proves |
|---|---|---|
| [`elliptic_11a1/`](elliptic_11a1) | Appendix L: the zeros of L(s, 11a1), the barriers, the far-field thresholds, and the theorem Λ ≤ t₀ + y₀²/2 | Every zero of L(s, 11a1) up to the stated height is simple and on the critical line; the barriers and thresholds of each row hold, which gives the η-deformed Riemann hypothesis for 11a1 at the stated η. |
| [`elliptic_rank123/`](elliptic_rank123) | Appendix L: three curves of positive rank | The same for 37a1, 389a1 and 5077a1 (ranks 1, 2, 3), with the central order proved exact. |
| [`prime_traces_11a1/`](prime_traces_11a1) | Appendix N: the sign condition on pairs of prime traces | Integer computation of the sign condition for 11a1 on every window below 5·10⁸, with every prime below 10⁹ (folder `bound/`). |
| [`shifted_pair/`](shifted_pair) | Appendix L: the local law for the shifted pair Λ(s − δ) ± Λ(s + δ), its converse, the far field of the iterated pair (the ladder), and the ladder closed for 11a1 and 5077a1 | `ladder_far_certificate.py` is a proof computation in ball arithmetic (python-flint/Arb): with the certified zeros and the local law it gives that every zero of Σ binom(11,k) Λ(s + 3(2k−11)/20, E) is on the critical line for E = 11a1 and 5077a1. The other files are numerical checks. Nothing here is Lean. In the scale where de Bruijn's range is 1 and the Riemann hypothesis is 0, the closed ladder is at 0.99; the Riemann hypothesis for L(s,E) is not proved. |
| [`moments/`](moments) | Appendix L: the Jensen–Pólya criterion for 11a1, 37a1, 389a1, 5077a1 — degrees 2 and 3, degree 2 at heat times, degrees up to T² at t = 0 — and a table of Jensen polynomials | `turan_certificate.py`, `cubic_certificate.py` and `jensen_certificate.py` are proof computations in ball arithmetic (python-flint/Arb). With the lemmas in the paper they give: degree 2 at every shift and every time t; degree 3 at every shift for −1/4 ≤ t ≤ 1/2; and 779 Jensen polynomials (d ≤ 20, n ≤ 40) certified hyperbolic. `reduced_certificate.py` is a proof computation for 37a1, 389a1 and 5077a1 (rank 1, 2, 3): the kernel divided by the central zero (its iterated tail integral) is positive and log-concave on a finite range, which with the paper's tail argument gives degree 2 at every shift for these curves at t = 0. `heat_turan_certificate.py` is a proof computation for the kernels themselves (sign pattern and log-concavity), which gives degree 2 at every shift at heat times: every real t for 37a1 and 389a1, t ≥ 0 for 5077a1. The paper also shows, with no new computation, that at t = 0 every Jensen polynomial of degree d ≤ T² is hyperbolic at every shift, T being the certified height of the zeros (a theorem of Obreschkoff and Chasse); the bound is finite for each T. The paper also proves the converse with an explicit bound (a zero off the line gives the Jensen polynomials of shift 0 a non-real zero from an explicit degree on); `converse_check.py` checks both bounds on test polynomials. The two implications are an equivalence with explicit bounds and prove neither side. Degree 3 at t ≠ 0 for these three curves is not proved (`selfconcordance_check.py` is a floating-point check only). Not Lean. The criterion in every degree at every shift is the Riemann hypothesis for L(s,E) and is not proved; degrees 2 and 3 also hold for small negative t, so they do not decide it. |

What these computations do **not** prove: the Riemann hypothesis for L(s, E). Each statement holds
below an explicit height, on an explicit range of primes, or for the deformed function at an explicit
time η > 0. At η = 0 the statement is the Riemann hypothesis for L(s, E), which is open.

Each folder has its own README with the commands, the run times and the result lines
(`RESULT: CERTIFIED ...`) of every log.
