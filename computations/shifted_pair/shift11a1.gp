\\ Check (not a proof) of the corollary on the shifted pair for 11a1:
\\ A(s) = Lambda(s - d, E) + Lambda(s + d, E), arithmetic normalisation (centre 1), d = lambda/2.
\\ The sign changes of A on the line Re s = 1 up to height T0 (A is real there, w_E = 1) are compared with
\\ the winding number of A around the rectangle 1/2 <= Re s <= 3/2, |Im s| <= T0.
default(realprecision, 38);
E = ellinit([0,-1,1,-10,-20]);
T0 = 60.005;
Ld = lfuninit(E, [1, 1.3, T0 + 1]);
Lam(s) = lfunlambda(Ld, s);
AA(s, d) = Lam(s - d) + Lam(s + d);
signchanges(d) = my(n = 0, h = 0.005, prev, cur); prev = sign(real(AA(1 + I*h/2, d))); forstep(t = 3*h/2, T0, h, cur = sign(real(AA(1 + I*t, d))); if(cur != prev, n++); prev = cur); n;
winding(d) = my(st = 0.01, tot = 0, a0, a1, p0); p0 = 0.5 - I*T0; a0 = AA(p0, d); forstep(x = 0.5 + st, 1.5, st, a1 = AA(x - I*T0, d); tot += arg(a1/a0); a0 = a1); forstep(y = -T0 + st, T0, st, a1 = AA(1.5 + I*y, d); tot += arg(a1/a0); a0 = a1); forstep(x = 1.5 - st, 0.5, -st, a1 = AA(x + I*T0, d); tot += arg(a1/a0); a0 = a1); forstep(y = T0 - st, -T0, -st, a1 = AA(0.5 + I*y, d); tot += arg(a1/a0); a0 = a1); a1 = AA(p0, d); tot += arg(a1/a0); round(tot/(2*Pi));
chk(d) = my(n = signchanges(d), z = winding(d)); print("d = ", d, " (lambda = ", 2*d, "): sign changes on 0 < Im s <= ", T0, ": ", n, ";  zeros in the rectangle by the winding number: ", z, ";  equal to twice the sign changes: ", if(z == 2*n, "yes", "NO"));
chk(0.05);
chk(0.25);
chk(0.45);
chk(0.5);
print("zeros of L(s,E) with 0 < Im s <= ", T0, ": ", #lfunzeros(E, T0));
quit
