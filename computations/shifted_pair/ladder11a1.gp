\\ Check (not a proof) of the decomposition used in the far-field theorem for the ladder, for 11a1:
\\ 2^n C_n(s) = W(s) + w_E conj(W(2 - conj s)),  W(s) = sum_{k>n/2} binom(n,k) Lambda(s + (2k-n) d) (+ half the middle term),
\\ and of the growth of |W(sigma + iT)| in sigma across the line Re s = 1.
default(realprecision, 38);
E = ellinit([0,-1,1,-10,-20]);
Ld = lfuninit(E, [1, 4.5, 64]);
Lam(s) = lfunlambda(Ld, s);
CC(s, n, d) = sum(k = 0, n, binomial(n, k)*Lam(s + (2*k - n)*d));
WW(s, n, d) = sum(k = 0, n, if(2*k > n, binomial(n, k)*Lam(s + (2*k - n)*d), if(2*k == n, binomial(n, k)*Lam(s)/2, 0)));
ident(n, d) = my(m = 0, s); for(i = 1, 20, s = 1 + (i - 10)*0.037 + I*(3.1*i + 0.7); m = max(m, abs(CC(s, n, d) - WW(s, n, d) - conj(WW(2 - conj(s), n, d)))/abs(CC(s, n, d)))); m;
mono(n, d, T) = my(w = sqrt(max(1 - 4*n*d^2, 0))/2, ok = 1, prev, cur); prev = abs(WW(1 - w + I*T, n, d)); for(i = 1, 40, cur = abs(WW(1 - w + 2*w*i/40 + I*T, n, d)); if(cur <= prev, ok = 0); prev = cur); ok;
chk(n, d) = my(lam = 2*d, w = sqrt(max(1 - n*lam^2, 0))); print("n = ", n, ", lambda = ", lam, ": n lambda^2 = ", n*lam^2, ", n lambda = ", n*lam, " > 1 + sqrt(1 - n lambda^2) = ", 1 + w, " ? ", if(n*lam > 1 + w, "yes", "no"), ";  identity error ", ident(n, d), ";  |W| increasing across the strip at T = 20, 40, 60: ", mono(n, d, 20), mono(n, d, 40), mono(n, d, 60));
chk(4, 0.225);
chk(6, 0.15);
chk(10, 0.1);
chk(3, 0.2);
quit
