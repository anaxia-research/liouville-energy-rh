\\ Actual values of c_m G_m, G_m = Lambda(s + m d)/Lambda(s + n d), of 1 + g, of g'/(1 + g) and of Re W'/W for 11a1,
\\ (n, lambda) = (11, 3/10), at moderate heights.  A check of the bounds used in the certificate; not part of the proof.
default(nbthreads, 1); default(threadsizemax, 2000000000); default(parisizemax, 6000000000);
default(realprecision, 38);
E = ellinit([0,-1,1,-10,-20]); n = 11; lam = 3/10; d = lam/2; om = sqrt(1 - n*lam^2)/2;
HT = 1002; Ld = lfuninit(E, [1.9, 1.0, HT]);
LL(s) = lfun(Ld, s);
lG(s, m) = (m - n)*d*log(sqrt(11)/(2*Pi)) + lngamma(s + m*d) - lngamma(s + n*d) + log(LL(s + m*d)/LL(s + n*d));
cc(m) = binomial(n, (n + m)/2);
gg(s) = sum(j = 1, 5, cc(n - 2*j)*exp(lG(s, n - 2*j)));
top(s) = log(sqrt(11)/(2*Pi)) + psi(s + n*d) + (log(LL(s + n*d + 1e-7)) - log(LL(s + n*d - 1e-7)))/2e-7;
show(T) = {my(s, h = 1e-6, g0, g1, tp);
  s = 1 - om + I*T;
  print("T = ", T, ", Q = ", precision(sqrt(11)*T/(2*Pi), 9));
  print("   |c_m G_m| at sigma = 1 - omega, m = 9, 7, 5, 3, 1: ", vector(5, j, precision(abs(cc(n - 2*j)*exp(lG(s, n - 2*j))), 6)));
  print("   Q^D |G_m| (to compare with (zeta(y)/zeta(y+D))^2 = 1.4553, 2.8131, 12.916 for m = 9, 7, 5): ", vector(3, j, precision(abs(exp(lG(s, n - 2*j)))*(sqrt(11)*T/(2*Pi))^(j*lam), 6)));
  print("   arg G_m + Pi D/2, m = 9, 7 (bounds 0.333, 0.927): ", vector(2, j, precision(imag(lG(s, n - 2*j)) + Pi*j*lam/2, 6)));
  for(i = 0, 4, s = 1 - om + 2*om*i/4 + I*T; g0 = gg(s); g1 = (gg(s + h) - gg(s - h))/(2*h); tp = top(s);
    print("   sigma = ", precision(real(s), 5), ": Re(1 + g) = ", precision(real(1 + g0), 6), ", |g'| = ", precision(abs(g1), 6), ", Re Lambda'/Lambda(top) = ", precision(real(tp), 6), ", Re W'/W = ", precision(real(tp + g1/(1 + g0)), 6)))};
show(200.3);
show(600.7);
show(1000.1);
quit
