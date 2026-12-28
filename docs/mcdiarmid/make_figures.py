"""Figures for the McDiarmid explainer. Example: n balls into n bins, f = # empty bins.
Moving one ball changes f by at most 1, so c_i = 1 and McDiarmid gives
P(|f - Ef| >= t) <= 2 exp(-2 t^2 / n).   Run: python3 -I make_figures.py"""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter

rng = np.random.default_rng(0)
def empty_bins(n, trials):
    out = np.empty(trials)
    for k in range(trials):
        out[k] = n - len(np.unique(rng.integers(0, n, n)))
    return out

# ---- Figure 1: empirical tail vs McDiarmid bound, several n, in units of sqrt(n)
fig, ax = plt.subplots(figsize=(6.4, 4.2))
s = np.linspace(0, 2.2, 200)
for n, c in [(25, "#9ecae1"), (100, "#4292c6"), (400, "#08519c")]:
    f = empty_bins(n, 20000); d = np.abs(f - f.mean())
    ax.semilogy(s, [(d >= x * np.sqrt(n)).mean() or np.nan for x in s], color=c, label=f"simulated, n={n}")
ax.semilogy(s, np.minimum(1, 2 * np.exp(-2 * s**2)), "k--", lw=2, label=r"McDiarmid: $2e^{-2t^2/n}$")
ax.set_xlabel(r"deviation $t$ in units of $\sqrt{n}$"); ax.set_ylabel(r"P(|f − E f| ≥ t)")
ax.set_ylim(1e-4, 1.5); ax.set_title("Empty bins: the bound holds, and is the same for every n")
ax.legend(frameon=False); fig.tight_layout(); fig.savefig("tail_vs_bound.png", dpi=160); plt.close(fig)

# ---- Animation: 100 balls into 100 bins; histogram of f builds with the envelope
n = 100; T = 120; side = 10
res = empty_bins(n, 4000); mu = res.mean()
x = np.arange(0, n + 1)
fig, (a1, a2) = plt.subplots(1, 2, figsize=(9, 4.2), gridspec_kw={"width_ratios": [1, 1.5]})
vals = []
def draw(k):
    a1.clear(); a2.clear()
    bins = rng.integers(0, n, n); cnt = np.bincount(bins, minlength=n); f = int((cnt == 0).sum()); vals.append(f)
    for b in range(n):
        r, c = divmod(b, side)
        a1.add_patch(plt.Rectangle((c, side - 1 - r), .9, .9, color="#d9d9d9" if cnt[b] == 0 else "#2b8cbe"))
        if cnt[b] > 1: a1.text(c + .45, side - 1 - r + .45, str(cnt[b]), ha="center", va="center", color="w", fontsize=7)
    a1.set_xlim(0, side); a1.set_ylim(0, side); a1.axis("off")
    a1.set_title(f"100 balls → 100 bins\nempty (grey) = {f}", fontsize=10)
    a2.hist(vals, bins=np.arange(10.5, 50.5, 1), color="#4292c6", density=True)
    t = np.linspace(0, 40, 200)
    a2.axvline(mu, color="k", lw=1)
    a2.fill_between(mu + t, 0, 0, alpha=0)
    for sgn in (-1, 1):
        a2.plot(mu + sgn * t, np.minimum(1, 2 * np.exp(-2 * t**2 / n)) * 0.16, "r--", lw=1.5,
                label="McDiarmid tail bound (scaled)" if sgn == 1 else None)
    a2.set_xlim(10, 50); a2.set_ylim(0, 0.2); a2.set_xlabel("number of empty bins"); a2.set_yticks([])
    a2.set_title(f"{len(vals)} trials: counts pile up near {mu:.0f}", fontsize=10); a2.legend(frameon=False, fontsize=8)
    fig.tight_layout()
FuncAnimation(fig, draw, frames=T).save("empty_bins.gif", writer=PillowWriter(fps=6))
