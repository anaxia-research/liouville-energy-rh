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
