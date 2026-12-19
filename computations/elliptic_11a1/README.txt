S21  box_cleared/ball   (Appendix L, subsection "The boxes of 11a1 in ball arithmetic")

Ball-arithmetic (FLINT/Arb, 256 bits) proofs of
  Proposition "Zeros of L(s,11a1) up to height 142060.5, in ball arithmetic"
  Proposition "Five barriers for 11a1, in ball arithmetic"
and hence part (i) of Theorem "Lambda <= 31/100 for 11a1".

seam.c   one program, four modes.  The header comment states the method and the four error
         bounds (E1)-(E4); they are Lemma "The seam on a rotated contour" of the paper.
           samples X                      rigorous values Phi(jh + iv), written to samples_X.txt
           zeros   X K P                  sign changes of the seam on (0,X] and N(T), T = X/2
           barrier X X0 t0n t0d y2n y2d   the barrier region at Re z in [X0,X0+1], t0 = t0n/t0d, y0^2 = y2n/y2d
           point   X t re im              H_t(re + i im), for validation
Build:   gcc -O2 -fopenmp -o seam seam.c -lflint -lm        (FLINT 3.0.1, which contains Arb)

Runs (two cores; the sample files are 36, 105, 171 and 297 MB and are not included; they are reproduced by
the first command of each group):
  ./seam samples 40621                          about 1 minute
  ./seam zeros   40621 40 128                   -> zeros_40621.log     N(20310.5) = 53531      3 minutes
  ./seam barrier 40621 40600 9 25 2 25          -> barrier_40600.log   t0 = 0.36, y0^2 = 0.08  3 minutes
  ./seam samples 109021                         about 10 minutes
  ./seam zeros   109021 40 128                  -> zeros_109021.log    N(54510.5) = 160798     15 minutes
  ./seam barrier 109021 58100 17 50 2 25        -> barrier_58100.log   t0 = 0.34, y0^2 = 0.08  10 minutes
  ./seam barrier 109021 109000 8 25 3 50        -> barrier_109000.log  t0 = 0.32, y0^2 = 0.06  7 minutes
  ./seam samples 170321                         about 25 minutes
  ./seam zeros   170321 48 192                  -> zeros_170321.log    N(85160.5) = 263304     35 minutes
  ./seam barrier 170321 170300 3 10 3 50        -> barrier_170300.log  t0 = 0.30, y0^2 = 0.06  30 minutes
  ./seam samples 284121                         -> samples_284121.log  68 minutes (three cores)
  ./seam zeros   284121 48 256                  -> zeros_284121.log    N(142060.5) = 462371   63 minutes
  ./seam barrier 284121 284100 7 25 3 50        -> barrier_284100.log  t0 = 0.28, y0^2 = 0.06  31 minutes
  ./seam  samples 376721                        -> samples_376721.log  165 minutes (two cores)
  ./seam2 zeros   376721 40 256                 -> zeros_376721.log    N(188360.5) = 629980   about 60 minutes
  ./seam  barrier 376721 376700 27 100 3 50     -> barrier_376700.log  t0 = 0.27, y0^2 = 0.06  70 minutes
seam2.c is seam.c with two changes in the mode "zeros", made to fit 8 GB of memory: the FFT length is the
least 2^a*{1,3,5,7} >= 2J+2 (here 5*2^20), and the Taylor coefficients are stored with 128-bit midpoints,
the rounding error going into their radii.  At X = 40621 and X = 109021 it reproduces the counts of seam.c.
Each log ends with a line "RESULT: CERTIFIED ..." (or "NOT CERTIFIED").

Checks of the program: L(1,E) = 0.2538418608559106843377589... is reproduced (printed by "zeros");
"./seam point 400 0.2 60 0.5" agrees with direct quadrature of the seam to 14 digits; and
(theta + arg L)/pi comes out as an integer to 18 digits or more.

kbox.c   the hypotheses of Theorem "The strip above a height" (the far-field threshold of the box) for
         11a1 at a given L, in ball arithmetic (128 bits): Proposition "The thresholds of five rows, in ball
         arithmetic".  It evaluates the same expressions as box_above_height.py (S19) and
         split_window_bound.py (S17); the a_n, n <= 10^7, are computed exactly from the eta product and the
         a_p are compared with split_window/ap11a1_1e7.txt (0 differences).
Build:   gcc -O2 -fopenmp -o kbox kbox.c -lflint -lm
Usage:   ./kbox tnum tden y2num y2den epsnum epsden n1 Lnum Lden [ap file]      about 30 seconds each
  ./kbox 9 25 2 25 15 100 100 9278 1000 ../../split_window/ap11a1_1e7.txt   -> kbox_040.log  (X = 40541.31)
  ./kbox 17 50 2 25 15 100 100 9637 1000                                    -> kbox_038.log  (X = 58050.97)
  ./kbox 8 25 3 50 12 100 100 10259 1000                                    -> kbox_035.log  (X = 108128.61)
  ./kbox 3 10 3 50 12 100 1000 10713 1000                                   -> kbox_033.log  (X = 170259.09)
  ./kbox 7 25 3 50 12 100 1000 11225 1000                                   -> kbox_031.log  (X = 284098.59)
  ./kbox 27 100 3 50 12 100 1000 11507 1000                                 -> kbox_030.log  (X = 376651.87)
kbox_spot.log: the same at L + 1/2, L + 2 and L + 10 in each row; kbox_spot031.log for the row 0.31, kbox_spot030.log for the row 0.30.

Not part of these computations: the proofs of the theorems they feed (the barrier criterion, the strip above
a height, de Bruijn's theorem) and the monotonicity in L used in the corollary on the box; these are analytic.
