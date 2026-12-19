Files for the subsection "Moments of the kernel: the Turan inequalities for 11a1" of Appendix L.

turan_certificate.py     PROOF COMPUTATION (python-flint 0.9 / Arb) for the lemma "The kernel of 11a1": with g = log Phi,
                         g''''(u) < 0 on 0 <= u <= 0.45, on 450 balls (largest upper bound -49.54); for u >= 0.45 the
                         sign is proved in the paper.  About 20 s.  -> turan_certificate_output.txt
jensen_certificate.py    PROOF COMPUTATION for the proposition "A certified table": the moments mu_{2m}, m <= 61, as
                         balls (rigorous integration of 2x eta(tau)^2 eta(11 tau)^2), the Turan quotients for m <= 60,
                         and the 779 Jensen polynomials J^{d,n}, 2 <= d <= 20, 0 <= n <= 40, each certified hyperbolic by
                         d sign changes at d + 1 points.  About 100 s.  -> jensen_certificate_output.txt
moments_check.py         a check in ordinary floating point (mpmath): g'(0) = g'''(0) = 0, g'''(u) < 0 and
                         u g'' - g' < 0 at sample points, L(1, 11a1) = 0.2538418608..., and the first Turan quotients.

cubic_certificate.py     PROOF COMPUTATION for the lemma "The kernel of 11a1, third order": with lambda = -(d/ds) log Phi(sqrt s),
                         the conditions lambda'' > 0, (lambda + 1/4) lambda'' < lambda'^2 and the two conditions on
                         a = lambda'/(lambda - 1/2) are certified for 0 < u <= 2 (50 pieces by mean values, then 22948 balls).
                         For u >= 2 they are proved in the paper.  About 40 s.  -> cubic_certificate_output.txt
hazard_check.py, lambda_check.py   floating-point checks (mpmath): the hazard rate h, the ratio h''^2/(4 h'^3) (at most
                         0.017 at the sample points; one value, at s = 4, is affected by numerical differentiation),
                         and lambda, lambda', lambda'' at sample points.

What is proved in degree 3: every Jensen polynomial of degree 3 of H_{E,t}, E = 11a1, is hyperbolic at every shift, for
-1/4 <= t <= 1/2.  It also holds for -1/4 <= t < 0, where the function has non-real zeros, so degree 3 gives no bound for
the de Bruijn-Newman constant either.

What is proved: the Turan inequalities (degree 2 of the Jensen-Polya criterion) for 11a1 at every order and every
time t, and the finite table.  What is not: the criterion in every degree at every shift, which is the Riemann
hypothesis for L(s, 11a1).  The Turan inequalities also hold for t < 0, where the heat-deformed function has
non-real zeros, so degree 2 alone gives no bound for the de Bruijn-Newman constant.

Curves of positive rank (lemma "The reduced kernels", theorem "The Turan inequalities for the four curves"):

reduced_certificate.py   PROOF COMPUTATION.  For 37a1 (r = 1), 389a1 (r = 2), 5077a1 (r = 3) the reduced kernel Phi_r, the r-fold
                         tail integral of the kernel, is positive and log-concave in u^2 on 0 <= u <= U (U = 1.9, 2.45, 3.1);
                         beyond U the statement is proved in the paper.  Run in the folder that holds an_*.txt.  About 2 minutes.
                         -> reduced_certificate_output.txt
an.gp, an_*.txt          the coefficients a_n of the three curves from PARI/GP (ellan), 3000 or 4000 terms.
reduced_moments.py       a check: the moments mu_{r+2m}, m <= 9, as balls, and the stated inequalities for m = 1..8.
                         -> reduced_moments_output.txt
Not treated for these three curves: degree 3, and the times t != 0 (where the zero at the centre is no longer of order r).

Every degree up to T^2 (theorem "Zeros in a sector", corollary "Every degree up to T^2, at every shift"):
  no new computation.  The corollary uses the certified heights of the zeros and the positivity of the moments.
  heat_moments_check.py computes, as a check, 99 Jensen polynomials (2 <= d <= 12, 0 <= n <= 8) of the reduced
  sequence of each of 37a1, 389a1, 5077a1 and finds all zeros real.

Heat times for the curves of positive rank (lemma "The kernels of 37a1, 389a1 and 5077a1", theorem "The Turan
inequalities at heat times"):

heat_turan_certificate.py  PROOF COMPUTATION.  Sign pattern of the kernel and log-concavity of |Phi(sqrt s)| (389a1) or
                           |Phi(sqrt s)/sqrt s| (37a1; 5077a1 on the interval where Phi > 0) on 0 < u <= U_M.  It imports
                           reduced_certificate.py and needs an_*.txt.  A few seconds.  -> heat_turan_certificate_output.txt
heat_moments_check.py      a check (mpmath): the Turan quotients at t = -1/2 ... 1/2 (5077a1: t >= 0), m = 1..8.
                           -> heat_moments_check_output.txt
selfconcordance_check.py   a check in floating point (numpy, scipy), NOT a proof: the self-concordance quotient of the
                           reduced kernels at heat times (remark "Degree three at heat times").
                           -> selfconcordance_check_output.txt
Not proved: degree 3 at t != 0 for 37a1, 389a1, 5077a1; any degree above T^2; the Riemann hypothesis for L(s,E).

From degrees to heights (theorem "A zero off the real axis is seen at a finite degree", corollary "Degrees give heights"):
  no proof computation.  converse_check.py (mpmath, a check, under a minute) takes four test polynomials with one pair of
  non-real zeros and compares the first degree at which a Jensen polynomial has a non-real zero with the lower bound of
  the theorem "Zeros in a sector" and the upper bound of part (i) of the new theorem.  -> converse_check_output.txt
  The two theorems together are an equivalence with explicit bounds; they do not prove the Riemann hypothesis for L(s,E).
