import numpy as np, math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"font.family": "serif", "font.size": 8, "axes.labelsize": 8,
                     "xtick.labelsize": 7, "ytick.labelsize": 7, "legend.fontsize": 7,
                     "axes.linewidth": 0.6, "lines.linewidth": 0.8, "pdf.fonttype": 42})
BLUE, ORANGE, GREEN, RED, GREY = "#2b6cb0", "#dd6b20", "#2f855a", "#c53030", "#718096"

# ---------- angular family ----------
d = np.loadtxt("data/fejer_samples.txt")
y, g2, g4, g8 = d[:, 0], d[:, 1], d[:, 2], d[:, 3]
ly = np.log10(y)
fig, ax = plt.subplots(1, 4, figsize=(6.3, 1.75), constrained_layout=True)
th = np.linspace(-math.pi, math.pi, 1201)
for M, c in ((2, BLUE), (4, ORANGE), (8, GREEN)):
    F = np.ones_like(th)
    for k in range(1, M):
        F += 2 * (1 - k / M) * np.cos(k * th)
    ax[0].plot(th, F, color=c, label=r"$M=%d$" % M)
ax[0].set_xticks([-math.pi, 0, math.pi]); ax[0].set_xticklabels([r"$-\pi$", "0", r"$\pi$"])
ax[0].set_xlabel(r"$\theta$"); ax[0].set_title(r"$F_M(\theta)$", fontsize=8)
ax[0].legend(frameon=False, loc="upper right", handlelength=1.2)
for a, gg, M, c, mean in ((ax[1], g2, 2, BLUE, 0), (ax[2], g4, 4, ORANGE, 0), (ax[3], g8, 8, GREEN, 4)):
    m = ly >= 3
    a.plot(ly[m], gg[m], color=c, lw=0.6)
    a.axhline(mean, color=GREY, ls="--", lw=0.6)
    a.set_xlabel(r"$\log_{10}y$")
    a.set_title(r"$G_{%d}(y)/\sqrt{y}$" % M, fontsize=8)
    a.set_xlim(3, 9)
ax[1].set_ylim(-0.8, 0.8); ax[2].set_ylim(-0.8, 0.8); ax[3].set_ylim(2.5, 5.5)
fig.savefig("XA-fig-angular.pdf")

# ---------- cost of a smaller bound for 11a1 ----------
L12 = math.log(4.77e9 * math.sqrt(11) / (4 * math.pi))
pts = [(0.32, 10.259), (0.30, 10.713), (0.28, 11.225), (0.27, 11.507), (0.12, L12)]
xs = np.array([1 / t for t, _ in pts]); ys = np.array([L for _, L in pts])
b, a = np.polyfit(xs, ys, 1)
fig, ax = plt.subplots(1, 2, figsize=(5.2, 1.9), constrained_layout=True)
xx = np.linspace(2.9, 8.8, 200)
ax[0].plot(xx, a + b * xx, color=GREY, ls="--", lw=0.7, label="fit")
ax[0].plot(xs[:4], ys[:4], "o", ms=3, color=BLUE, label="ball arithmetic")
ax[0].plot(xs[4:], ys[4:], "s", ms=3, color=ORANGE, label="double precision")
ax[0].set_xlabel(r"$1/t_0$"); ax[0].set_ylabel(r"$L(t_0,y_0)$")
ax[0].legend(frameon=False, loc="upper left")
B = np.linspace(0.13, 0.33, 200)
T = 0.5 * 4 * math.pi * np.exp(a + b / (B - 0.03)) / math.sqrt(11)
ax[1].semilogy(B, T, color=BLUE)
ax[1].axhline(188360.5, color=RED, ls=":", lw=0.7)
ax[1].text(0.325, 188360.5 * 2.2, r"certified height $188360.5$", color=RED, fontsize=6.5)
ax[1].plot([0.30], [376651.87 / 2], "o", ms=3, color=BLUE)
ax[1].plot([0.15], [4.77e9 / 2], "s", ms=3, color=ORANGE)
ax[1].set_xlabel(r"bound $t_0+y_0^2/2$ on $\Lambda_E$"); ax[1].set_ylabel(r"height to certify")
ax[1].invert_xaxis()
fig.savefig("XA-fig-cost.pdf")
print("fit", a, b)
