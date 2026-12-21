import json, re, math
def ball(s):
    m = re.match(r'\[([-0-9.e+]+) \+/- ([0-9.e+-]+)\]', s.strip()); return float(m.group(1)), float(m.group(2))
rank = {14:0,15:0,17:0,19:0,43:1,53:1,433:2,4614:0,32:0}
label = {14:'$14$a$1$',15:'$15$a$1$',17:'$17$a$1$',19:'$19$a$1$',43:'$43$a$1$',53:'$53$a$1$',433:'$433$a$1$',4614:'$[1,0,0,-12,0]$',32:'$E_{0}$'}
recs = []
d = [json.loads(l) for l in open('zeros32a_runs_big.log') if l.startswith('{')][-1]; d['N']=32; d['w']=1; recs.append(d)
for f in ('zerosE_A.log','zerosE_B.log'):
    recs += [json.loads(l) for l in open(f) if l.startswith('{')]
worst = dict(err_real=0, err_seg=0, rem=0, node=0, ratio=1e999)
rows = []
for d in recs:
    N, w, T, n = d['N'], d['w'], d['T'], d['sign_changes']
    c, cr = ball(d['count']); a, ar = ball(d['argL1T'])
    r = rank[N]; M = 2*c
    assert abs(M - (2*n + r)) + 2*cr < 0.5, (N, M, n, r)
    th = c - a/math.pi
    for k, key in (('err_real','err_real'),('err_seg','err_seg'),('rem','rem')):
        worst[k] = max(worst[k], ball(d[key])[0])
    worst['node'] = max(worst['node'], d['max_node_radius']); worst['ratio'] = min(worst['ratio'], ball(d['min_ratio'])[0])
    rows.append((N, '%s & $%d$ & $%s1$ & $%d$ & $%s$ & $%s$ & $%s$ & $%.3f$ & $%.4f$ & $%s$\\\\' % (
        label[N], N, '+' if w == 1 else '-', r, ('%.1f' % T), f'{n:,}'.replace(',', r'\,'), f'{2*n+r:,}'.replace(',', r'\,'), th, a, f"{d['points']:,}".replace(',', r'\,')), n, r, T))
order = [32,14,15,17,19,43,53,433,4614]
rows.sort(key=lambda x: order.index(x[0]))
open('rows_zeros9.tex','w').write('\n'.join(x[1] for x in rows) + '\n')
print(open('rows_zeros9.tex').read()); print(worst)
print('total zeros |gamma|<=T, eight curves:', sum(2*x[2]+x[3] for x in rows if x[0]!=32))
