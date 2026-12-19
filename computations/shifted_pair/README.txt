Checks for the subsection "A local law for the shifted pair" of Appendix L.  They are checks, not proofs:
the statements are proved in the paper from the certified zeros.

jensen_check.py      random real polynomials: every non-real zero of e^{i theta} f(z + i lambda) + e^{-i theta} f(z - i lambda)
                     lies in a disc |z - a|^2 < b^2 - lambda^2 of a non-real zero a +- ib of f (728 non-real zeros, none
                     outside); real zeros outside the discs are simple; and the ladder bound sqrt(n (Delta^2 - n lambda^2)).
                     python3 jensen_check.py   (mpmath, 60 digits, about one minute)  -> jensen_check_output.txt
shift11a1.gp         11a1: for delta = 0.05, 0.25, 0.45, 0.5 the function Lambda(s - delta) + Lambda(s + delta) has 47 sign
                     changes on Re s = 1, 0 < Im s <= 60.005, and the winding number around the rectangle
                     1/2 <= Re s <= 3/2, |Im s| <= 60.005 is 94 = 2 * 47.   gp -q shift11a1.gp  -> shift11a1_output.txt
