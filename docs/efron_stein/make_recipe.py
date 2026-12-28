"""Recipe figure for the Efron-Stein explainer.  Run: python3 -I make_recipe.py"""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
rng = np.random.default_rng(3)
n = 5; i = 2
X = rng.random(n); new = 0.12; Y = X.copy(); Y[i] = new
f = np.sum  # first example: the sum

fig = plt.figure(figsize=(10.5, 6.6))
gs = fig.add_gridspec(2, 6, height_ratios=[1, 1.05], hspace=0.62, wspace=1.2)
def bars(ax, v, ghost=None, title=""):
    cols = ["#9ecae1"] * n; cols[i] = "#d94801" if ghost is not None else "#08519c"
    ax.bar(range(1, n + 1), v, color=cols)
    if ghost is not None: ax.bar([i + 1], [ghost], fill=False, edgecolor="k", ls="--", lw=1.2)
    ax.set_ylim(0, 1.15); ax.set_xticks(range(1, n + 1)); ax.set_xlabel("input"); ax.set_yticks([]); ax.set_title(title, fontsize=10)
a = fig.add_subplot(gs[0, 0:2]); bars(a, X, title=f"1. a sample X\nf(X) = sum = {f(X):.2f}")
b = fig.add_subplot(gs[0, 2:4]); bars(b, Y, ghost=X[i], title=f"2. redraw input {i+1} only\nf after redraw = {f(Y):.2f}")
c = fig.add_subplot(gs[0, 4:6]); c.axis("off")
c.text(0, 0.85, "3. how far did f move?", fontsize=10, fontweight="bold")
c.text(0, 0.55, f"change in f = {f(X)-f(Y):+.2f}", fontsize=10)
c.text(0, 0.28, "Efron–Stein: do this for every\ninput, average the squares,\nadd them up, take half.", fontsize=9)

# bottom: per-input contributions vs Var f, for a sum and for a max (n = 5 uniform inputs)
R = 200000; Xs = rng.random((R, n)); Xp = rng.random((R, n))
def contrib(fun):
    f0 = fun(Xs); out = []
    for j in range(n):
        Z = Xs.copy(); Z[:, j] = Xp[:, j]; out.append(0.5 * ((f0 - fun(Z)) ** 2).mean())
    return np.array(out), f0.var()
for k, (name, fun) in enumerate([("f = sum of the inputs", lambda A: A.sum(1)), ("f = largest input", lambda A: A.max(1))]):
    ax = fig.add_subplot(gs[1, 3 * k:3 * k + 3]); cs, v = contrib(fun)
    ax.bar([0], [cs.sum()], color="#d94801", width=0.5)
    bottom = 0
    for j, cj in enumerate(cs):
        ax.bar([0], [cj], bottom=bottom, width=0.5, color=plt.cm.Oranges(0.35 + 0.1 * j), edgecolor="w"); bottom += cj
    ax.bar([1], [v], color="#08519c", width=0.5)
    ax.set_xticks([0, 1]); ax.set_xticklabels(["Efron–Stein bound:\n5 pieces, one per input", "actual Var f"], fontsize=9)
    ax.set_ylim(0, max(cs.sum(), v) * 1.25); ax.set_yticks([]); ax.set_title(name, fontsize=10)
    ax.text(0, cs.sum() * 1.03, f"{cs.sum():.3f}", ha="center", fontsize=9); ax.text(1, v * 1.03, f"{v:.3f}", ha="center", fontsize=9)
fig.suptitle("The Efron–Stein recipe, and what it adds up to", fontsize=12, y=0.99)
fig.savefig("es_recipe.png", dpi=160, bbox_inches="tight")
