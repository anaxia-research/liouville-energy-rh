import json, math
from flint import arb, ctx
ctx.prec = 160
D = {json.loads(l)['label']: json.loads(l) for l in open('data/anchor_ball_out.jsonl')}
def near(x, dec):
    m = float(arb(x).mid()); return f"{m:.{dec}f}"
def down(x, dec):
    lo = arb(arb(x).lower())
    v = math.floor(float(lo.mid()) * 10**dec) / 10**dec
    assert arb(v) <= lo
    return f"{v:.{dec}f}"
def down_sci(x, sig):
    lo = float(arb(arb(x).lower()).mid())
    e = math.floor(math.log10(lo)); m = lo / 10**e
    mm = math.floor(m * 10**(sig-1)) / 10**(sig-1)
    assert mm * 10**e <= lo
    return f"${mm:.{sig-1}f}\\cdot10^{{{e}}}$"
def kdec(K):
    v = float(arb(K).mid()); return 4 if v < 100 else 4
names = {"11a1": "$11$a$1$", "37a1": "$37$a$1$", "389a1": "$389$a$1$", "5077a1": "$5077$a$1$"}
print("% anchor table")
for lab in ("11a1", "37a1", "389a1", "5077a1"):
    d = D[lab]
    print(f"{names[lab]} & ${d['r']}$ & ${near(d['cr'],6)}$ & ${near(d['K'],4)}$ & ${down(d['kappa_lo'],5)}$ & ${down(d['radius_lo'],4)}$ & ${down(d['rho_lo'],4)}$ & {down_sci(d['tstar'],4)}\\\\")
print("% more table")
more = [("11a3","[0,-1,1,0,0]","6.3626"),("14a1","[1,0,1,4,-6]","5.5793"),("15a1","[1,1,1,-10,-10]","5.2392"),
        ("17a1","[1,-1,1,-1,-14]","4.7420"),("19a1","[0,1,1,-9,-15]","5.0391"),("32a2","[0,0,0,-1,0]","3.6748"),
        ("43a1","[0,1,1,0,0]","4.4947"),("53a1","[1,-1,1,0,0]","4.5086"),("433a1","[1,0,0,0,1]","3.1365"),("4614","[1,0,0,-12,0]","1.3524")]
for lab, co, gam in more:
    d = D[lab]; w = "+1" if d['w']==1 else "-1"
    print(f"${d['N']}$ & ${co}$ & ${w}$ & ${d['r']}$ & ${near(d['cr'],5)}$ & ${near(d['K'],4)}$ & ${down(d['kappa_lo'],5)}$ & ${down(d['radius_lo'],4)}$ & {down_sci(d['tstar'],4)} & ${gam}$\\\\")
# radii summary
mx = max(max(float(arb(D[l]['cr']).rad()), float(arb(D[l]['K']).rad())) for l in D)
print("% max radius", mx)
