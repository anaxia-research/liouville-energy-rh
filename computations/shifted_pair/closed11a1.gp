\\ Check (not a proof) of the theorem "The three layers closed for one ladder" at low height, for 11a1:
\\ C(s) = sum_{k=0}^{11} binom(11,k) Lambda(s + 3(2k-11)/20) has as many sign changes on Re s = 1, 0 < Im s <= H,
\\ as half the winding number around the rectangle 1/2 <= Re s <= 3/2, |Im s| <= H.
default(realprecision, 38); default(parisizemax, 4000000000);
E = ellinit([0,-1,1,-10,-20]);
H = 60.005; Ld = lfuninit(E, [1, 2.3, 62]);
Lam(s) = lfunlambda(Ld, s);
CC(s) = sum(k = 0, 11, binomial(11, k)*Lam(s + 3*(2*k - 11)/20));
{ch = 0; pv = real(CC(1 + 0.0005*I)); forstep(t = 0.0105, H, 0.01, cu = real(CC(1 + I*t)); if(cu*pv < 0, ch++); pv = cu);}
seg(a, b, K) = my(tot = 0, z0 = CC(a), z1); for(j = 1, K, z1 = CC(a + (b - a)*j/K); tot += arg(z1/z0); z0 = z1); tot;
wn = (seg(1.5 - I*H, 1.5 + I*H, 24000) + seg(1.5 + I*H, 0.5 + I*H, 400) + seg(0.5 + I*H, 0.5 - I*H, 24000) + seg(0.5 - I*H, 1.5 - I*H, 400))/(2*Pi);
print("sign changes of C(1 + it) on 0 < t <= ", H, ": ", ch);
print("winding number around the rectangle: ", precision(wn, 12), "   (2 * sign changes = ", 2*ch, ")");
print("max |Im C(1 + it)| / |C(1 + it)| at t = 10.3, 33.3: ", precision(abs(imag(CC(1 + 10.3*I)))/abs(CC(1 + 10.3*I)), 5), ", ", precision(abs(imag(CC(1 + 33.3*I)))/abs(CC(1 + 33.3*I)), 5));
quit
