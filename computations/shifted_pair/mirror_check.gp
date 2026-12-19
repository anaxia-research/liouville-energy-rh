\\ Check (not a proof) of the lemma "The mirror line" for 11a1: |L(w)/L(w+D)| <= ((sqrt N/2 pi)|1+w|)^(D(1-theta)) C^theta
\\ on the strip 1 - D/2 <= Re w <= 3/2 + eps, with equality of |Lambda(w)| and |Lambda(w+D)| on the left edge.
default(realprecision, 38); default(parisizemax, 4000000000);
E = ellinit([0,-1,1,-10,-20]); Ld = lfuninit(E, [1.9, 1.75, 302]);
LL(s) = lfun(Ld, s);
chk(D, eps) = {my(C = (zeta(1 + eps)/zeta(1 + eps + D))^2, worst = 0, edge = 0, b, w, th, bd, t);
  for(i = 0, 20, b = 1 - D/2 + (1/2 + eps + D/2)*i/20; th = (b - 1 + D/2)/(1/2 + eps + D/2);
    for(j = 1, 60, t = 5*j + 0.37*i; w = b + I*t; bd = ((sqrt(11)/(2*Pi))*abs(1 + w))^(D*(1 - th))*C^th; worst = max(worst, abs(LL(w)/LL(w + D))/bd)));
  for(j = 1, 60, t = 5*j + 0.11; w = 1 - D/2 + I*t; edge = max(edge, abs(log(abs(lfunlambda(Ld, w)/lfunlambda(Ld, w + D))))));
  print("D = ", D, ", eps = ", eps, ": largest |L(w)/L(w+D)| / bound over 1260 points = ", precision(worst, 6), " (must be <= 1);  largest |log |Lambda(w)/Lambda(w+D)|| on the left edge = ", precision(edge, 3))};
chk(6/5, 1/5);
chk(3/2, 9/50);
quit
