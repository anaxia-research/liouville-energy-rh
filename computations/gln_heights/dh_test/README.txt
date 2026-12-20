Supplementary File S24, folder dh_test: the Davenport-Heilbronn function in ball arithmetic
==========================================================================================

Statements of the paper (The Deformed Riemann Hypothesis in GL(n)):
  Proposition (The Davenport-Heilbronn function has zeros off the line, in ball arithmetic),
  Corollary (The test).

f(s) = (1 - i xi)/2 L(s,chi) + (1 + i xi)/2 L(s,chibar), chi mod 5 with chi(2) = i,
xi = (sqrt(10 - 2 sqrt 5) - 2)/(sqrt 5 - 1). Its coefficients Re chi(m) + xi Im chi(m) are real, and
F(s) = (5/pi)^{(s+1)/2} Gamma((s+1)/2) f(s) satisfies F(s) = F(1-s): a functional equation of degree one with the
Gamma factor of a Hodge matrix, but no Euler product.

    gcc -O2 -o dh dh.c -lflint -lm ; ./dh

The program (FLINT 3 / Arb, 256-bit balls) checks chi(2) = i and F(s) = F(1-s) at three points, and for four zeros
off the critical line applies the Krawczyk test on a square of half side 1e-30:
K = z0 - f(z0)/f'(z0) + (1 - f'(B)/f'(z0))(B - z0) lies inside B, and |1 - f'(B)/f'(z0)| < 1, so f has exactly one
zero in B. Output: dh.log. Zeros near 0.8085 + 85.6993i, 0.6508 + 114.1633i, 0.5744 + 166.4793i, 0.7243 + 176.7025i.

The point of the test: a functional equation, real coefficients and a Gamma factor do not give the Riemann
hypothesis; every proof of this paper uses the Euler product at the places listed in the Corollary.
