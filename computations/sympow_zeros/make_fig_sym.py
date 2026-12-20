import numpy as np, math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"font.family": "serif", "font.size": 8, "axes.labelsize": 8,
                     "xtick.labelsize": 7, "ytick.labelsize": 7, "legend.fontsize": 7,
                     "axes.linewidth": 0.6, "lines.linewidth": 0.8, "pdf.fonttype": 42})
BLUE, ORANGE, GREEN, RED, GREY = "#2b6cb0", "#dd6b20", "#2f855a", "#c53030", "#718096"


fig, ax = plt.subplots(2, 3, figsize=(6.3, 3.1), constrained_layout=True)
for row, (lab, offs) in enumerate((("11a1", (0, 0, 2/3)), ("37a1", (2, 3, 8/3)))):
    d = np.loadtxt("data/sym_samples_%s.txt" % lab)
    ly = np.log10(d[:, 0]); m = ly >= 3
    for col, (M, c) in enumerate(((2, BLUE), (4, ORANGE), (6, GREEN))):
        a = ax[row, col]; g = d[:, col + 1]
        a.plot(ly[m], g[m], color=c, lw=0.6)
        a.axhline(offs[col], color=GREY, ls="--", lw=0.6)
        a.set_xlim(3, 8)
        a.set_title(r"$%s$, $G^{\mathrm{Sym}}_{%d}(y)/\sqrt{y}$" % (lab.replace("a1", r"\mathrm{a}1"), M), fontsize=7.5)
        lo, hi = g[m].min(), g[m].max(); pad = 0.25 * max(hi - lo, 0.4)
        a.set_ylim(min(lo, offs[col]) - pad, max(hi, offs[col]) + pad)
        if row == 1: a.set_xlabel(r"$\log_{10}y$")
        print(lab, M, round(lo, 3), round(hi, 3), "offset", offs[col])
fig.savefig("XA-fig-sympow.pdf")
