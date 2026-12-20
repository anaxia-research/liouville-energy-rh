Supplementary File S24 (folder gln_heights)
===========================================

Theorem (Higher heights in degrees three to six), Lemma (smoothed contour formula),
Table (higher heights), Remark (what the computations show).

lsym.c   C program with FLINT 3 / Arb (ball arithmetic).
         gcc -O2 -o lsym lsym.c -lflint -lmpfr -lgmp -lm
         ./lsym k T a beta H dt h Y Yfar N P apfile outprefix d
           k      symmetric power of 11a1 (degree k+1); c = 1/2 + a
           beta   Gaussian width;  theta = (k+1) pi / 4 is fixed in the program
           H, dt  windows t0 in 5Z+5/2 of half-width H = 2.5, grid step dt = 0.025
           h      trapezoidal step (a multiple of dt); Y window half-width; Yfar far cut-off
           N      Dirichlet coefficients; P working precision (bits); d strip half-width (a/2)
           apfile int32 a_p of 11a1 for the primes in increasing order, as written by sym_constants.py (S23)
         Output: one JSON line (sign_changes, undetermined, count = ball of 2 Delta / pi, top_ok, ...),
                 outprefix_zeros.txt (each sign change: the two grid points around it),
                 outprefix_grid.txt (every 20th grid point: t, sign, ball of Z(t)).
         A run proves the statement for (k,T) when undetermined = 0, top_ok = 1 and the ball "count"
         contains the single integer 2*sign_changes (+1 when k = 5, the forced central zero).

Runs used (data/):
  ./lsym 2 700 50 0.01 2.5 0.025 0.175 240 603   76264 870 ap_11a1.bin r2 25
  ./lsym 3 150 50 0.01 2.5 0.025 0.175 260 532  156466 919 ap_11a1.bin r3 25
  ./lsym 4  50 40 0.02 2.5 0.025 0.15  180 332  615825 822 ap_11a1.bin r4 20
  ./lsym 5  20 30 0.04 2.5 0.025 0.125 120 209 3164327 696 ap_11a1.bin r5 15
Checks at the heights of the earlier theorems:
  ./lsym 2 50 20 0.02 2.5 0.025 0.2 90 200 5000 320 ap_11a1.bin t2_50 10      -> 128 zeros
  ./lsym 3 30 20 0.02 2.5 0.025 0.2 204 260 22000 360 ap_11a1.bin v3 10       -> 92 zeros
  ./lsym 4 10 25 0.04 2.5 0.025 0.175 100 160 177864 491 ap_11a1.bin v4 12.5  -> 26 zeros

choose.py         chooses the parameters from the size of the integrand (python-flint)
check_formula.py  the smoothed contour formula against PARI/GP lfunlambda (Sym^2, small height)
rows_higher.py    the table rows and the numbers of the remark, from r*.json and r*_zeros.txt;
                  it asserts the three conditions above for every k

Note on exactness: every node l*h and every grid point j*dt is formed in ball arithmetic. Forming them
in double precision first introduces errors of 1e-16 that ball arithmetic cannot see, which the
cancellation in the sums (up to e^500) magnifies; an early version of the program had this defect.
