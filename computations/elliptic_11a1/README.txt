S21  box_cleared/ball   (Appendix L, subsection "The boxes of 11a1 in ball arithmetic")

Ball-arithmetic (FLINT/Arb, 256 bits) proofs of
  Proposition "Zeros of L(s,11a1) up to height 255260.5, in ball arithmetic"
  Proposition "Seven barriers for 11a1, in ball arithmetic"
  Proposition "The thresholds of seven rows, in ball arithmetic"
and hence Theorem "Lambda <= 29/100 for 11a1".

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
seam3.c is seam2.c with two new modes:
           msamples X [Mdir]              the samples, by the series where it has at most Mdir terms (default 600)
                                          and otherwise by the modular group (Lemma "The samples by the modular
                                          group"): reduction of tau = ix/sqrt(11) to the fundamental domain of
                                          SL2(Z), the Gamma_0(11) and Fricke transformation laws of f, and at most
                                          about 420 terms of the q-series; the time falls from order X^2 to order
                                          X log X (at X = 510521, one minute against about five hours)
           cmp X j0 step count            the two methods at chosen nodes
         The modes zeros and barrier are those of seam2.c.
Build:   gcc -O2 -fopenmp -o seam3 seam3.c -lflint -lm
  ./seam3 msamples 510521                       -> samples_510521.log  1 minute
  ./seam3 zeros    510521 40 256                -> zeros_510521.log    N(255260.5) = 878424   90 minutes (10 GB swap file)
  ./seam3 barrier  510521 510500 13 50 3 50     -> barrier_510500.log  t0 = 0.26, y0^2 = 0.06  39 minutes
Validation of the modular samples at X = 40621 (both sample files are reproduced by the commands above):
  ./seam samples 40621 (direct) and ./seam3 msamples 40621 (modular): cmpfiles.c compares them ball by ball,
  cmp_samples_40621.log: 433278 balls, 0 pairs that do not overlap, largest midpoint difference 0.0023 of
  the sum of the radii; zeros_40621_modular.log: the zero count from the modular samples, N(20310.5) = 53531,
  with the same arg L(1+iT) and L(1,E) as zeros_40621.log.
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
  ./kbox 13 50 3 50 12 100 1000 11811 1000                                  -> kbox_029.log  (X = 510464.62)
kbox_spot.log: the same at L + 1/2, L + 2 and L + 10 in each row; kbox_spot031.log for the row 0.31, kbox_spot030.log for the row 0.30,
kbox_spot029.log for the row 0.29.
kbox_scan.txt: the least L, found by bisection with kbox, for further pairs (t0, y0^2): for the bound 0.29,
(0.265, 0.05), (0.27, 0.04) and (0.25, 0.08) give larger boxes than (0.26, 0.06); for the bound 0.28,
(0.24, 0.10) and (0.25, 0.06) give X = 655449.55 and 707913.09.

Not part of these computations: the proofs of the theorems they feed (the barrier criterion, the strip above
a height, de Bruijn's theorem) and the monotonicity in L used in the corollary on the box; these are analytic.
