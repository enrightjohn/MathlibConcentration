"""Efron-Stein with a cargo plane: 12 pallets sit along the hold at fixed positions; each pallet's weight is random
and independent (uniform 1 to 5 tonnes).  f = where the plane balances (its center of gravity, metres from the nose).
For pallet i, Var_i f = variance of f as that pallet's weight alone ranges over its distribution (others fixed).
Efron-Stein: Var f <= E[sum_i Var_i f].   Run: python3 -I make_cargo.py"""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
from matplotlib.patches import Polygon, Rectangle

n = 12; LO, HI = 1.0, 5.0
X = 6 + 3.0 * np.arange(n)                       # pallet centres, metres from the nose
rng = np.random.default_rng(5)
def cg(w): return (w * X).sum(-1) / w.sum(-1)     # w has shape (..., n)
GRID = np.linspace(LO, HI, 41)
def curve(w, i): T = np.tile(w, (len(GRID), 1)); T[:, i] = GRID; return cg(T)
def wiggles(w): return np.array([curve(w, i).var() for i in range(n)])
big = rng.uniform(LO, HI, (40000, n)); VAR = float(cg(big).var())
ES = float(np.mean([wiggles(rng.uniform(LO, HI, n)).sum() for _ in range(400)]))
print(f"long run: Var f = {VAR:.3f}, E sum Var_i f = {ES:.3f}, ratio {ES/VAR:.2f}", flush=True)

BG, INK, STEEL, WARM, SKY = "#f4f8fb", "#1f2a37", "#2f5d8a", "#e4572e", "#dbe9f4"
plt.rcParams.update({"figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
                     "axes.labelcolor": INK, "xtick.color": INK, "ytick.color": INK, "axes.edgecolor": "#8aa0b5"})
fig, (A, B, C) = plt.subplots(1, 3, figsize=(13.2, 4.6), gridspec_kw={"width_ratios": [1.7, 0.9, 0.7]})
TF = 24; LAYOUTS = 3; state = {}
def plane(ax):
    ax.add_patch(Polygon([[1, 0.6], [4, 0.2], [42, 0.2], [46, 3.4], [44, 4.6], [6, 4.6], [1.5, 3.2]], closed=True, fc=SKY, ec=STEEL, lw=1.8, zorder=0))
    ax.add_patch(Polygon([[38, 4.6], [43, 8.3], [46, 8.3], [46, 3.4]], closed=True, fc=SKY, ec=STEEL, lw=1.8, zorder=0))        # tail fin
    ax.add_patch(Polygon([[16, 0.9], [27, 0.9], [20, -2.6], [14, -2.6]], closed=True, fc="#c4d7e8", ec=STEEL, lw=1.5, zorder=0))  # wing
    ax.plot([2, 46], [1.1, 1.1], color="#8aa0b5", lw=1, zorder=1)
def draw(k):
    L, rest = divmod(k, 2 * TF); seg, t = divmod(rest, TF)
    if t == 0 and seg == 0:
        w = rng.uniform(LO, HI, n); state.update(w=w, infl=wiggles(w))
        cn = curve(w, 0); state["yr"] = (cn.min(), cn.max())
    w0, infl = state["w"], state["infl"]
    i = 0 if seg == 0 else int(np.argmin(np.abs(X - cg(w0))))
    w = w0.copy(); w[i] = LO + (HI - LO) * t / (TF - 1); c = cg(w); cv = curve(w0, i)
    for ax in (A, B, C): ax.clear()
    plane(A); m = max(infl.max(), 1e-9)
    for j in range(n):
        h = 0.5 * w[j]
        A.add_patch(Rectangle((X[j] - 1.2, 1.1), 2.4, h, fc=plt.cm.YlOrRd(0.1 + 0.9 * infl[j] / m), ec=INK if j == i else "#7a5c00", lw=3 if j == i else 0.8, zorder=3))
        A.text(X[j], 1.1 + h + 0.15, f"{w[j]:.1f}", ha="center", fontsize=6.5, zorder=4)
    A.add_patch(Polygon([[c - 1.1, -3.4], [c + 1.1, -3.4], [c, -0.1]], closed=True, fc=INK, zorder=5))
    A.plot([0, 48], [-3.4, -3.4], color=INK, lw=1.2)
    A.text(c, -4.4, f"balance point: {c:.1f} m from the nose", ha="center", fontsize=9.5, fontweight="bold", color=STEEL)
    A.set_xlim(0, 48); A.set_ylim(-5.4, 9); A.set_aspect("equal"); A.axis("off")
    A.set_title("a cargo plane with 12 pallets of random weight (tonnes, on each box)\nbox color: how much the balance point wiggles if that pallet's weight alone changes", fontsize=9)
    B.plot(GRID, cv, color=STEEL, lw=2.5); B.plot([w[i]], [c], "o", color=WARM, ms=10)
    lo, hi = state["yr"]; B.set_ylim(lo - 0.1 * (hi - lo), hi + 0.1 * (hi - lo))
    B.set_xlabel("weight of the outlined pallet (tonnes)"); B.set_ylabel("balance point (m from nose)")
    B.set_title("a pallet at the nose end" if seg == 0 else "the pallet nearest the balance point", fontsize=9, color=WARM)
    B.text(0.5, 0.06, f"its wiggle (variance) = {cv.var():.3f}", transform=B.transAxes, ha="center", fontsize=9)
    C.bar([0], [ES], color=WARM, width=0.5); C.bar([1], [VAR], color=STEEL, width=0.5)
    C.plot([0], [infl.sum()], "o", color=INK, ms=8, zorder=5)
    C.text(0, ES * 1.02, f"{ES:.2f}", ha="center", fontsize=9); C.text(1, VAR * 1.02, f"{VAR:.2f}", ha="center", fontsize=9)
    C.set_xticks([0, 1]); C.set_xticklabels(["sum of all pallets'\nwiggles (avg of 400)", "variance of the\nbalance point\n(40,000 loads)"], fontsize=8)
    C.set_ylim(0, max(ES, infl.sum()) * 1.3); C.set_yticks([]); C.set_title("Efron–Stein: left bar ≥ right bar", fontsize=9)
    C.text(0.5, -0.27, f"units: m²; dot = this load (load {L+1} of {LAYOUTS})", transform=C.transAxes, ha="center", fontsize=7.5)
    fig.tight_layout()
FuncAnimation(fig, draw, frames=LAYOUTS * 2 * TF, repeat=False).save("es_cargo.gif", writer=PillowWriter(fps=12))
