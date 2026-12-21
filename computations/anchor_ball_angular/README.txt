Supplementary File S22: anchor_ball_angular
===========================================

Programs and outputs for Proposition L.21 (the anchor constants in ball arithmetic),
Section L.11 item 8 (the angular family), and Figures 65 and 69 of
"Proof of the Riemann Hypothesis for eta-Deformed L-Functions in GL(n)".

Requirements: Python 3.11 or later, python-flint 0.9 (Arb), cypari2 (PARI/GP 2.15 or later),
numpy and matplotlib for the figures, a C compiler for fejer_energy.c.

Run order
---------
1. python3 anchor_ball.py > anchor_ball_out.jsonl
   Ball arithmetic at 160 bits for the fourteen curves of Tables 43 and 54:
   enclosures of |c_r|, K_E and J, and rigorous lower bounds for kappa_E,
   (1/2) sqrt(kappa_E), rho_E and t_E.  About 5 seconds.
2. python3 table_rows.py
   Prints the table rows: |c_r| and K_E rounded to nearest, the last four columns
   rounded down, each rounding checked against the ball.
3. python3 fejer_constants.py 8 > fejer_constants.log
   PARI/GP, 60 digits: functional-equation check, root number and -L_k'/L_k(1) for
   1 <= k <= 7; the constants f_2, f_4, f_8 (written to fejer_constants.json).
4. gcc -O3 -march=native -o fejer_energy fejer_energy.c -lm
   ./fejer_energy 1e9 3 2 <f_2> 4 <f_4> 8 <f_8> > fejer_run_1e9.log
   Writes fejer_samples.txt (G_M(y)/sqrt(y) on a logarithmic grid, 400 points per decade)
   and prints the extremes per decade.  About 65 seconds.
5. python3 make_figs.py
   Figures XA-fig-angular.pdf and XA-fig-cost.pdf.

Status
------
Step 1 is a computation in ball arithmetic: every number carries a proved error bound,
the series remainder and the tail of each integral are bounded explicitly, and the sign
of the kernel is proved on every interval where |Phi| is integrated as +-Phi.
Steps 3 and 4 are numerical (PARI/GP high precision; extended double precision) and are
not part of any proof.

data/
-----
anchor_ball_out.jsonl, fejer_constants.json, fejer_constants.log,
fejer_run_1e9.log, fejer_samples.txt
