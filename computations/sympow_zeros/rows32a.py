import json, re, glob
rows = {}
for f in ['zeros32a_small.log', 'zeros32a_runs.log', 'zeros32a_runs_big.log']:
    try:
        for l in open(f):
            if l.startswith('{'):
                d = json.loads(l); rows[d['T']] = d
    except FileNotFoundError:
        pass
out = []
for T in sorted(rows):
    d = rows[T]
    cnt = d['count']; m = re.match(r'\[([0-9.]+) \+/- ([0-9.e-]+)\]', cnt)
    mid = round(float(m.group(1))); rad = float(m.group(2))
    assert mid == d['sign_changes'], (T, mid, d['sign_changes'])
    e = int(('%e' % rad).split('e')[1]) + 1
    mr = re.match(r'\[([0-9.e+]+)', d['min_ratio']).group(1); mr = float(mr)
    me = int(('%e' % mr).split('e')[1])
    errs = (float(d['err_real'].strip('[]').split()[0]), float(d['err_seg'].strip('[]').split()[0]))
    out.append((T, d['sign_changes'], e, d['points'], me, errs))
    print(f"${T}$ & ${d['sign_changes']}$ & ${d['sign_changes']}\\pm10^{{{e}}}$ & ${d['points']:,}$ & $>10^{{{me}}}$\\\\".replace(',', '\\,'))
print('% max err real', max(o[5][0] for o in out), 'seg', max(o[5][1] for o in out))
