"""Figures for the Efron-Stein explainer.  Example: f(X) = max of n independent uniform(0,1) variables.
Changing one input can move f by almost 1 (so McDiarmid's c_i = 1 and its variance bound is n/4), but a
typical resampling barely moves f.  Run: python3 -I make_figures.py"""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter

rng = np.random.default_rng(0)

# ---- Figure: variance vs Efron-Stein bound vs McDiarmid bound (log-log)
ns = np.array([5, 10, 20, 40, 80, 160, 320]); R = 40000
var, es = [], []
for n in ns:
    X = rng.random((R, n)); Xp = rng.random((R, n))
    f = X.max(1); var.append(f.var())
    # resample coordinate i, i = 0 .. n-1 (same law for all i, so average over i)
    terms = []
    for i in range(min(n, 8)):
        Y = X.copy(); Y[:, i] = Xp[:, i]; terms.append(((f - Y.max(1)) ** 2).mean())
    es.append(0.5 * n * np.mean(terms))
fig, ax = plt.subplots(figsize=(6.4, 4.2))
ax.loglog(ns, ns / 4, "k--", lw=2, label=r"McDiarmid: $\mathrm{Var} f\leq \sum c_i^2/4 = n/4$")
ax.loglog(ns, es, "o-", color="#d94801", label=r"Efron–Stein: $\frac{1}{2}\sum_i E[(f-f^{(i)})^2]$ (simulated)")
ax.loglog(ns, var, "s-", color="#08519c", label=r"actual $\mathrm{Var} f$ (simulated)")
ax.set_xlabel("n inputs"); ax.set_ylabel("variance of f = max of n uniforms")
ax.set_title("Efron–Stein sees that resampling rarely moves the max", fontsize=10); ax.legend(frameon=False, fontsize=8)
fig.tight_layout(); fig.savefig("es_vs_mcdiarmid.png", dpi=160); plt.close(fig)

# ---- Animation: resample one input at a time and record how much f moves
n = 20; X = rng.random(n); deltas = []; T = 40
fig, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.2), gridspec_kw={"width_ratios": [1.3, 1]})
def draw(k):
    global X
    a1.clear(); a2.clear(); i = rng.integers(n); new = rng.random(); old = X[i]
    f0 = X.max(); Y = X.copy(); Y[i] = new; f1 = Y.max(); deltas.append(f1 - f0)
    a1.plot(X, np.zeros(n), "o", color="#9ecae1", ms=8)
    a1.plot([old], [0], "o", color="k", ms=10, label="input being resampled (old)")
    a1.plot([new], [0.02], "o", color="#d94801", ms=10, label="new value")
    a1.axvline(f0, color="#08519c", lw=1.5, label=f"max before = {f0:.2f}")
    a1.axvline(f1, color="#d94801", lw=1.5, ls="--", label=f"max after = {f1:.2f}")
    a1.set_xlim(0, 1); a1.set_ylim(-0.1, 0.3); a1.set_yticks([]); a1.legend(frameon=False, fontsize=7, loc="upper left")
    a1.set_title(f"n = {n}: resample input {i}", fontsize=10)
    d = np.array(deltas); moved = (np.abs(d) > 1e-12).mean()
    a2.hist(d, bins=np.linspace(-1, 1, 41), color="#d94801")
    a2.set_xlabel("change in the max"); a2.set_yticks([])
    a2.set_title(f"{len(d)} resamplings: f moved in {100*moved:.0f}%,  mean (change)² = {np.mean(d**2):.4f}", fontsize=9)
    X = X.copy()  # keep X fixed: each frame resamples a fresh coordinate of the same sample
    fig.tight_layout()
FuncAnimation(fig, draw, frames=T, repeat=False).save("resample_max.gif", writer=PillowWriter(fps=4))
