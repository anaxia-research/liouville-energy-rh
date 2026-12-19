"""Numerical checks (not proofs) of the lemmas behind the explicit far-field theorem.
 1. |psi(s) - log s + 1/(2s)| <= 1/(12 Re(s) |s|).
 2. |Gamma(1 + D/2 + i tau)/Gamma(1 - D/2 + i tau)| <= |2 - D/2 + i tau|^D for 1 < D < 2.
 3. The image of the unit circle under xi -> (1 - u xi)/(1 - v xi), 0 <= u <= v < 1: modulus <= (1-u)/(1-v),
    |arg| <= arcsin((v-u)/(1-uv))."""
import mpmath as mp, random
mp.mp.dps = 30; random.seed(11)
w1 = w2 = w3a = w3b = mp.mpf(0)
for _ in range(4000):
    x = mp.mpf(random.uniform(0.05, 6)); t = mp.mpf(random.uniform(-200, 200)); s = mp.mpc(x, t)
    w1 = max(w1, abs(mp.digamma(s) - mp.log(s) + 1/(2*s))*12*x*abs(s))
    D = mp.mpf(random.uniform(1.0001, 1.9999)); t = mp.mpf(random.choice([random.uniform(-3, 3), random.uniform(-300, 300)]))
    lhs = mp.exp(mp.re(mp.loggamma(mp.mpc(1 + D/2, t)) - mp.loggamma(mp.mpc(1 - D/2, t))))
    w2 = max(w2, lhs/abs(mp.mpc(2 - D/2, t))**D)
    v = mp.mpf(random.uniform(0, 0.99)); u = v*mp.mpf(random.uniform(0, 1)); xi = mp.expjpi(random.uniform(-1, 1))
    q = (1 - u*xi)/(1 - v*xi)
    w3a = max(w3a, abs(q)*(1 - v)/(1 - u)); w3b = max(w3b, abs(mp.arg(q)) - mp.asin((v - u)/(1 - u*v)))
print("1. largest |psi(s) - log s + 1/(2s)| * 12 Re(s) |s| over 4000 points: %s  (must be <= 1)" % mp.nstr(w1, 8))
print("2. largest |Gamma(1+D/2+it)/Gamma(1-D/2+it)| / |2-D/2+it|^D over 4000 points: %s  (must be <= 1)" % mp.nstr(w2, 8))
print("3. largest |q| (1-v)/(1-u): %s (must be <= 1);  largest |arg q| - arcsin((v-u)/(1-uv)): %s (must be <= 0)" % (mp.nstr(w3a, 8), mp.nstr(w3b, 3)))
