import json, re, math
from flint import acb, arb, ctx
ctx.prec=200
def mus_of(k):
    mus=[]
    for j in range(0,k+1):
        if 2*j<k: a=k-2*j; mus+=[a/2,a/2+1]
    if k%2==0: mus.append((k//2)%2)
    return mus
def theta(k,T):  # Im log (Q^{s/2} gamma(s)) at s=1/2+iT, continuous from T=0
    s=acb(0.5,T); f=s/2*acb(11**k).log()
    for mu in mus_of(k):
        z=(s+mu)/2; f+= z.lgamma() - z*acb.pi().log()
    return f.imag
def ball_mid_rad(s):
    m=re.match(r'\[([-0-9.e+]+) \+/- ([0-9.e+-]+)\]',s.strip()); return float(m.group(1)),float(m.group(2))
rows=[]; out={}
for k in (2,3,4,5):
    d=json.load(open(f'r{k}.json'))
    assert d['undetermined']==0 and d['top_ok']==1, (k,d)
    c,cr=ball_mid_rad(d['count']); n=d['sign_changes']; eps=d['eps']
    target=2*n+(1 if eps<0 else 0)
    assert abs(c-target)<=cr and cr<0.25, ('count ball must contain the integer',k,c,cr,target)
    T=d['T']; th=float(theta(k,T).mid()); sm=2/math.pi*th
    z=[tuple(map(float,l.split())) for l in open(f'r{k}_zeros.txt')]
    first=z[0]
    S=target-sm
    out[k]=dict(n=n,count=target,S=S,first=first,ball=d['count'])
    def th(x): return '{:,}'.format(x).replace(',',r'\,')
    e=int(math.floor(math.log10(cr))); m_=math.ceil(cr/10**e)
    rows.append(f"${k}$ & ${T:g}$ & ${th(n)}$ & ${target}\\pm{m_:.0f}{{\\cdot}}10^{{{e}}}$ & ${sm:.3f}$ & $({first[0]:.3f},{first[1]:.3f})$ & ${d['c']:g}$ & ${d['beta']:g}$ & ${d['h']:g}$ & ${d['Y']:g}$ & ${th(d['N'])}$ & ${d['P']}$\\\\")
json.dump({str(k):{'n':o['n'],'count':o['count'],'S':o['S'],'first':o['first']} for k,o in out.items()},open('higher_numbers.json','w'))
open('rows_higher.tex','w').write('\n'.join(rows)+'\n')
print(open('rows_higher.tex').read()); print(json.dumps({k:{kk:(round(v,4) if isinstance(v,float) else v) for kk,v in o.items()} for k,o in out.items()},indent=0))
