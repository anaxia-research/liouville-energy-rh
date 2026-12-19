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
