Zeros of 37a1, 389a1 and 5077a1 in ball arithmetic (Proposition "Zeros of 37a1, 389a1 and 5077a1, in ball
arithmetic" and Theorem "The Riemann hypothesis below a bound" of Appendix L).

seamE.c   seam.c for an arbitrary elliptic curve: conductor, sign and central order from the environment
          (SEAM_N, SEAM_W, SEAM_R), coefficients a_n from a file (SEAM_AN).  The mode "samples" also proves the
          sign of the functional equation; the mode "zeros" counts sign changes and the total number of zeros
          by the argument principle.     gcc -O2 -fopenmp -o seamE seamE.c -lflint -lm
an.gp     the coefficient files (PARI/GP 2.15.4, ellan, 250000 terms each); conductors and root numbers.
run3b.sh  the three runs:  ./seamE samples X ; ./seamE zeros X 40 192   with X = 2T
          5077a1, X = 10001: 108 s + 50 s;  389a1, X = 20001: 143 s + 128 s;  37a1, X = 40001: 186 s + 251 s
          (two cores, 256 bits).
Results (zeros_*.log):
  37a1    T = 20000.5   56477 sign changes   total 112955 = 2*56477 + 1   CERTIFIED
  389a1   T = 10000.5   29777 sign changes   total  59556 = 2*29777 + 2   CERTIFIED
  5077a1  T =  5000.5   15829 sign changes   total  31661 = 2*15829 + 3   CERTIFIED
Checks: zeros_37a1_10001.log, zeros_389a1_4001.log, zeros_5077a1_2001.log give 11913, 4930 and 2654, the counts
of the double-precision table of the paper; r11_eta_z.log is the run for 11a1 at X = 400 (233 zeros, L(1,E)).
The sample files (several hundred MB) are not included; "samples" regenerates them.

Bounds for the de Bruijn-Newman constant of 37a1, 389a1 and 5077a1 (subsection "Three curves of positive rank"
of Appendix L: Propositions on the extended zeros, the thresholds and the barriers, and the Theorem with
Lambda <= 0.38, 0.35, 0.33).

kboxE.c   kbox.c for an arbitrary curve: the conductor from the environment (KBOX_N), the a_p for p <= 10^7 from a
          file of lines "p a_p"; the a_n, n <= 10^5, follow by multiplicativity.  With KBOX_N=11 and the a_p of 11a1
          it reproduces ../kbox_033.log exactly.      gcc -O2 -fopenmp -o kboxE kboxE.c -lflint -lm
ap.gp     the a_p files (PARI/GP 2.15.4, ellap, every prime p <= 10^7); prints conductor, root number, rank.
an5077a1_500k.gp   500000 coefficients of 5077a1 (the run at X = 20321 reads about 479400); an.gp gives 250000.
Thresholds (rows t0, y0^2, eps, n1, L):
  KBOX_N=37   ./kboxE 17 50 2 25 15 100 100 10085 1000 ap37a1.txt      -> kbox_37a1_038.log   X = 49541.47
  KBOX_N=389  ./kboxE 8 25 3 50 12 100 100 10835 1000 ap389a1.txt      -> kbox_389a1_035.log  X = 32345.64
  KBOX_N=5077 ./kboxE 3 10 3 50 12 100 1000 11650 1000 ap5077a1.txt    -> kbox_5077a1_033.log X = 20227.26
  kboxE_spot.log: the same at L + 1/2, L + 2 and L + 10.
Zeros and barriers (seamE.c, one core each):
  37a1    X = 49621  zeros: 71761 sign changes, total 143523 = 2*71761 + 1   barrier X0 = 49600, t0 = 0.34, y0^2 = 0.08: 11600 cells, least margin 0.43, CERTIFIED
  389a1   X = 32421  zeros: 50760 sign changes, total 101522 = 2*50760 + 2   barrier X0 = 32400, t0 = 0.32, y0^2 = 0.06: 11520 cells, least margin 0.31, CERTIFIED
  5077a1  X = 20321  zeros: 34457 sign changes, total 68917 = 2*34457 + 3   barrier X0 = 20300, t0 = 0.30, y0^2 = 0.06: 11200 cells, least margin 0.19, CERTIFIED
Each log ends with "RESULT: CERTIFIED".
