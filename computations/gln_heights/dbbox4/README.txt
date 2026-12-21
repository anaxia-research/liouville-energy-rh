Supplementary File S24, folder dbbox4: the bound Lambda_{3,E} <= 0.27 for Sym^3 of 11a1 (an L-function of GL(4))
================================================================================================================

Statements of the paper (The Deformed Riemann Hypothesis in GL(n)):
  Lemma (The strip in degree four), Lemma (The Euler product in degree four),
  Theorem (The strip above a height in degree four), Corollary (The box for a bound on Lambda_{3,E}),
  Proposition (Zeros of L(s, Sym^3 E), E = 11a1, up to height 520, in ball arithmetic),
  Proposition (Thresholds in degree four, in ball arithmetic),
  Proposition (A barrier in degree four, in ball arithmetic),
  Theorem (Lambda_{3,E} <= 27/100 for Sym^3 of 11a1).

Every program uses ball arithmetic (FLINT 3 / Arb); every number carries a proved error bound.
Nothing here is a Lean formalization.

1. gam4.c -- the Gamma-factor inequality (EC:eq:gamma4) of the strip lemma in degree four,
   gamma_3(u) = Gamma_C(u+1/2) Gamma_C(u+3/2), Q = 2 + 2 eps.
     gcc -O2 -o gam4 gam4.c -lflint -lm ; ./gam4 15 100 200
   Checks f(tau) < 0 on 0 <= tau <= 200 (bisection, each piece a ball), for eps = 0.15.
   With the lemma (factor e^{2/(3 tau)} for tau >= 200) this gives A = e^{1/300}.
   Log: gam4_eps015.log (1603635 pieces, largest upper bound -1.26e-11).

2. kbox4.c -- the hypotheses of the theorem "The strip above a height in degree four" for Sym^3 of 11a1.
     gcc -O2 -fopenmp -o kbox4 kbox4.c -lflint -lm
     ./kbox4 tnum tden y2num y2den epsnum epsden n1 Lnum Lden [offsets...]     (t0, y0^2, eps, n1, L)
     ./kbox4 ... bisect span                                                     (least L on the grid 0.001)
   a_n of 11a1 for n <= 10^7 are computed exactly from q prod (1-q^n)^2 (1-q^{11n})^2; the integers
   D_k = p^{3k/2} lambda_3(p^k) from the recurrence of the Euler factor,
     D_k = A D_{k-1} - B D_{k-2} + p^3 A D_{k-3} - p^6 D_{k-4},  A = a_p^3 - 2p a_p,  B = p(a_p^4 - 3p a_p^2 + 2p^2),
   and C(m) = m^{3/2} lambda_3(m), checked against |lambda_3(m)| <= d_4(m) for m <= 10^5.
   Logs (each at L*, L*+1/2, L*+2, L*+10, all with eps = 0.15, n1 = 1000):
     kbox4_t036_y008_e015.log   bound 0.40: L* = 10.869, X = 476.81,  9 cells
     kbox4_t032_y006_e015.log   bound 0.35: L* = 11.051, X = 522.23, 15 cells
     kbox4_t030_y006_e015.log   bound 0.33: L* = 11.203, X = 563.47, 12 cells
     kbox4_t028_y006_e015.log   bound 0.31: L* = 11.453, X = 638.49, 11 cells
     kbox4_t026_y006_e015.log   bound 0.29: L* = 11.818, X = 766.33, 12 cells
     kbox4_t024_y006_e015.log   bound 0.27: L* = 12.319, X = 984.47, 14 cells
   Each ends with "RESULT: CERTIFIED: the hypotheses of the theorem hold at this L".
   (Here X = 2T = 4 pi (e^{L*}/11^{3/2})^{1/2}.)

3. lsymd.c -- identical to ../dbbox3/lsymd.c (the evaluator of Theorem "Higher heights" with the options
   DUMPA=file:tlo:thi and LOADA=file).
     run_zeros_520.sh: ./lsymd 3 520 40 0.01 2.5 0.025 0.15 245 750 2120452 891 ap_11a1.bin zeros_520 20
   zeros_520.json: sign_changes 1727, undetermined 0, top_ok 1, count = [3454 +/- 4.79e-20].
   So every zero of L(s, Sym^3 11a1) with |Im s| <= 520 is simple and on the line: 3454 zeros.
   zeros_520_intervals.txt lists the 1727 sign changes; the first 380 are those of the run to 150 of the
   parent folder (identical intervals). Run time 3132 s on one core. A3_520_full.txt.gz holds the values A_l.

4. bar4.c -- the barrier: for every t in [0, 0.24], H_{3,t} has no zero with 985 <= Re z <= 986 and
   Im z >= y_b(t) = (0.06 + 2(0.24 - t))^{1/2}.
     gcc -O2 -o bar4 bar4.c -lflint -lm
     BAR_Y=240 BAR_YFAR=750 ./bar4 A3_520_full.txt 985 24 100 6 100 3.5796 0.15
   (3.5796 is an upper bound for Zcal_4(1.65); kbox4 prints [3.57953034872 +/- 3.57e-12].)
   Method of bar3.c with the constants of degree four: four Gamma_R factors (2 mu = 3, 5, 1, 3), q = 11^3,
   theta = pi, ell = log(11^{3/2} (tau/2 pi)^2) + i pi, and the bound for |Lambda| off the disc from the lemmas
   of degree four (B = Zcal_4(b) e^{1/600} (1 + (7/2 + 3 eps)^2/tau^2)^{(1+2eps)/2} e^{L(b-1)}).
   Total error below 2e-678 against values of order 1e-668 to 1e-663; 563752 cells, each a complex ball that
   excludes 0; run time 93 s.
   Checks: gausschk_985.log (GAUSSCHK=1 NOCELLS=1): closed-form moments against the trapezoidal rule in v,
   relative differences below 1e-20; at t = 0 on the real axis the model reproduces Z(492.5) and Z(493.0) of
   zeros_520_grid.txt.
   Log: barrier_985.log, ending with "RESULT: no zero of H_{3,t} in the barrier region for t in [0,t0]".

With the barrier criterion (Theorem "Barrier criterion for the blur"), the zeros to 520 >= (985+1)/2,
and the row 0.27 of the table (X = 984.47 < 985), these give Lambda_{3,E} <= 0.24 + 0.06/2 = 0.27.
This is not the Riemann hypothesis for L(s, Sym^3 E), which is the statement Lambda_{3,E} = 0.
