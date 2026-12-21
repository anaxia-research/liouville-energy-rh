Supplementary File S24, folder dbbox3: the bound Lambda_{2,E} <= 0.33 for Sym^2 of 11a1
=========================================================================================

Statements of the paper (The Deformed Riemann Hypothesis in GL(n)):
  Lemma (The strip in degree three), Lemma (The Euler product in degree three),
  Theorem (The strip above a height in degree three), Corollary (The box for a bound on Lambda_{2,E}),
  Proposition (Zeros of L(s, Sym^2 E), E = 11a1, up to height 1600, in ball arithmetic),
  Proposition (Thresholds in degree three, in ball arithmetic),
  Proposition (A barrier in degree three, in ball arithmetic),
  Theorem (Lambda_{2,E} <= 33/100 for Sym^2 of 11a1).

Every program uses ball arithmetic (FLINT 3 / Arb); every number carries a proved error bound.
Nothing here is a Lean formalization.

1. gam3.c -- the Gamma-factor inequality (EC:eq:gamma3) of the strip lemma.
     gcc -O2 -o gam3 gam3.c -lflint -lm ; ./gam3 12 100 200 ; ./gam3 15 100 200
   Checks f(tau) < 0 on 0 <= tau <= 200 (bisection, each piece a ball), for eps = 0.12 and 0.15.
   With the lemma (factor e^{2/tau} for tau >= 200) this gives A = e^{1/100}.
   Logs: gam3_eps012.log (620383 pieces), gam3_eps015.log (588310 pieces).

2. kbox3.c -- the hypotheses of the theorem "The strip above a height in degree three" for Sym^2 of 11a1.
     gcc -O2 -fopenmp -o kbox3 kbox3.c -lflint -lm
     ./kbox3 tnum tden y2num y2den epsnum epsden n1 Lnum Lden [offsets...]     (t0, y0^2, eps, n1, L)
     ./kbox3 ... bisect span                                                     (least L on the grid 0.001)
   a_n of 11a1 for n <= 10^7 are computed exactly from q prod (1-q^n)^2 (1-q^{11n})^2; lambda_2 from the
   recurrence of the Euler factor (integers m lambda_2(m), checked against |lambda_2(m)| <= d_3(m)).
   Logs (each at L*, L*+1/2, L*+2, L*+10):
     kbox3_t036_y008_e015.log   bound 0.40: L* = 9.323,  X = 1271.26, 11 cells
     kbox3_t034_y006_e012.log   bound 0.37: L* = 9.822,  X = 1773.00, 10 cells
     kbox3_t032_y006_e012.log   bound 0.35: L* = 10.174, X = 2241.94, 11 cells
     kbox3_t030_y006_e012.log   bound 0.33: L* = 10.583, X = 2944.70, 12 cells
   Each ends with "RESULT: CERTIFIED: the hypotheses of the theorem hold at this L".

3. lsymd.c -- the evaluator lsym.c of this folder's parent (Theorem "Higher heights"), unchanged except for two
   options: DUMPA=file:tlo:thi writes the values A_l = Lambda(c + i l h) for tlo <= l h <= thi (arb_dump_str),
   and LOADA=file reads them back instead of summing the Dirichlet series.
     run_zeros_1600.sh: ./lsymd 2 1600 40 0.01 2.5 0.025 0.15 240 800 344284 800 ap_11a1.bin zeros_1600 20
   zeros_1600.json: sign_changes 4690, undetermined 0, top_ok 1, count = [9380 +/- 4.81e-20].
   So every zero of L(s, Sym^2 11a1) with |Im s| <= 1600 is simple and on the line: 9380 zeros.
   zeros_1600_intervals.txt lists the 4690 sign changes (the first 1776 are those of the run to 700).
   Run time 2402 s on one core. A_1600_full.txt.gz holds the values A_l (input of bar3).

4. bar3.c -- the barrier: for every t in [0, 0.30], H_{2,t} has no zero with 2945 <= Re z <= 2946 and
   Im z >= y_b(t) = (0.06 + 2(0.30 - t))^{1/2}.
     gcc -O2 -o bar3 bar3.c -lflint -lm
     BAR_Y=240 BAR_YFAR=800 ./bar3 A_1600_full.txt 2945 30 100 6 100 4.6371 0.15
   Method: Gaussian form of the seam; Taylor polynomial of Lambda_2 of degree 360 at u_c from the
   windowed contour sums (error bounds of the evaluator on the disc); Gaussian moments in closed form;
   tails of the Gaussian bounded by the strip lemma, the Euler product, the functional equation and the
   Stirling expansion; per slab of length 0.01 in t a model e^{i ell w/2} N(w, t), re-expanded about the
   centre of each block of 0.25 x 0.2; 227699 cells, each a complex ball that excludes 0.
   Checks in the program: GAUSSCHK=1 compares the closed-form moments with the trapezoidal rule in v
   (agreement to 1e-22); at t = 0 on the real axis the model reproduces the values Z(t) of zeros_1600_grid.txt.
   Log: barrier_2945.log, ending with "RESULT: no zero of H_{2,t} in the barrier region for t in [0,t0]".

With the barrier criterion (Theorem "Barrier criterion for the blur"), the zeros to 1600 >= (2945+1)/2,
and the row 0.33 of the table (X = 2944.70 < 2945), these give Lambda_{2,E} <= 0.30 + 0.06/2 = 0.33.
This is not the Riemann hypothesis for L(s, Sym^2 E), which is the statement Lambda_{2,E} = 0.
