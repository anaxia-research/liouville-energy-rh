Checks for the subsection "A local law for the shifted pair" of Appendix L.  They are checks, not proofs:
the statements are proved in the paper from the certified zeros.

jensen_check.py      random real polynomials: every non-real zero of e^{i theta} f(z + i lambda) + e^{-i theta} f(z - i lambda)
                     lies in a disc |z - a|^2 < b^2 - lambda^2 of a non-real zero a +- ib of f (728 non-real zeros, none
                     outside); real zeros outside the discs are simple; and the ladder bound sqrt(n (Delta^2 - n lambda^2)).
                     python3 jensen_check.py   (mpmath, 60 digits, about one minute)  -> jensen_check_output.txt
shift11a1.gp         11a1: for delta = 0.05, 0.25, 0.45, 0.5 the function Lambda(s - delta) + Lambda(s + delta) has 47 sign
                     changes on Re s = 1, 0 < Im s <= 60.005, and the winding number around the rectangle
                     1/2 <= Re s <= 3/2, |Im s| <= 60.005 is 94 = 2 * 47.   gp -q shift11a1.gp  -> shift11a1_output.txt
converse_check.py    random real polynomials: for every zero a + ib of f with b > lambda, a real theta and a non-real point
                     a + iy, y >= b - lambda, are found at which e^{i theta} f(z + i lambda) + e^{-i theta} f(z - i lambda)
                     vanishes (382 zeros, residuals below 1e-46).  This is the converse to the disc theorem
                     (Proposition "What the shifted pairs see").   python3 converse_check.py  -> converse_check_output.txt
ladder11a1.gp        11a1, the ladder sum_k binom(n,k) Lambda(s + (2k - n) delta), lambda = 2 delta: the decomposition into
                     two halves W(s) + w_E conj(W(2 - conj s)) used in the proof of the far-field theorem for the ladder
                     (relative error below 2e-38 at 20 points), and whether |W(sigma + iT)| increases in sigma across the
                     strip of the zeros at T = 20, 40, 60.  It does for (n, lambda) = (4, 0.45); it does not yet at these
                     heights for (6, 0.3) and (10, 0.2), where the threshold of the theorem is higher; (3, 0.4) does not
                     satisfy the hypothesis of the theorem.  The theorem itself is proved in the paper for all heights
                     above a threshold that is not computed.   gp -q ladder11a1.gp  -> ladder11a1_output.txt

Files for the theorems "An explicit far field for the ladder" and "The three layers closed for one ladder".

ladder_far_certificate.py   THE PROOF COMPUTATION of the second theorem, in ball arithmetic (python-flint 0.9 / Arb, 160 bits).
                     It evaluates the quantities S0, S1 and t of the first theorem as balls and tests S0 < 1 and
                     t > S1/(1 - S0), for (n, lambda) = (11, 3/10): 11a1 at T = 188360 and 5077a1 at T = 10160
                     (both CERTIFIED).  A third run, 11a1 with (11, 73/250) at T = 10^6, is CERTIFIED as an inequality,
                     but the zeros of L(s, 11a1) are not certified up to that height, so it gives no theorem.
                     python3 ladder_far_certificate.py   (about 15 s)   -> ladder_far_certificate_output.txt
                     python3 ladder_far_certificate.py scan   searches (n, lambda) for the four curves at their heights.
closed11a1.gp        check at low height, 11a1: sum_k binom(11,k) Lambda(s + 3(2k-11)/20) has 47 sign changes on
                     Re s = 1, 0 < Im s <= 60.005, and winding number 94 around the rectangle 1/2 <= Re s <= 3/2.
lemma_checks.py      checks of the digamma bound, of the Gamma quotient on the mirror line and of the circle lemma
                     (4000 random points each).
mirror_check.gp      check of the lemma "The mirror line" for 11a1 (2 x 1260 points, heights up to 300).
ladder_terms_11a1.gp, ladder_terms_11a1_3000.gp
                     the terms c_m G_m, 1 + g, g' and Re W'/W computed for 11a1 at heights 200, 600, 1000 and 3000,
                     to compare with the bounds of the certificate (each bound holds; Re W'/W is between 5 and 7.6).
All of these except ladder_far_certificate.py are checks, not proofs.  A run of the comparison at height 20000 was
started and stopped at its time limit without output; no check above height 3000 was made.
