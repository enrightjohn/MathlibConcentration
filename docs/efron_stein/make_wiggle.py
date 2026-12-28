"""'Wiggle one input at a time' picture of Efron-Stein, for f(x1, x2) = x1 * x2 with independent uniform inputs.
Var f = 7/144 ~ 0.0486.  Wiggling input 1 alone (input 2 held at x2) has variance x2^2/12; input 2 alone: x1^2/12.
Averaged over where the dot sits, these are 1/36 each, total 1/18 ~ 0.0556 >= Var f.  Run: python3 -I make_wiggle.py"""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter

rng = np.random.default_rng(5)
g = np.linspace(0, 1, 200); F = np.outer(g, g)           # F[row=x2, col=x1] = x1*x2
VAR = 7 / 144
fig = plt.figure(figsize=(11.2, 3.9))
gs = fig.add_gridspec(1, 3, width_ratios=[1.15, 1, 1], wspace=0.35)
A, B, C = (fig.add_subplot(gs[0, k]) for k in range(3))
s1, s2 = [], []                                           # wiggle variances seen so far

def draw(k, pt=None):
    for ax in (A, B, C): ax.clear()
    if k == 0: s1.clear(); s2.clear()
    x1, x2 = rng.random(2) if pt is None else pt
    w1, w2 = x2 ** 2 / 12, x1 ** 2 / 12
    s1.append(w1); s2.append(w2)
    A.imshow(F, origin="lower", extent=[0, 1, 0, 1], cmap="Blues", vmin=0, vmax=1)
    A.plot([0, 1], [x2, x2], color="#d94801", lw=2.5); A.plot([x1, x1], [0, 1], color="#238b45", lw=2.5)
    A.plot([x1], [x2], "o", color="k", ms=8)
    A.set_xlabel("input 1"); A.set_ylabel("input 2"); A.set_title("f = input 1 × input 2  (darker = larger)", fontsize=9)
    B.plot(g, g * x2, color="#d94801", lw=2.5, label=f"wiggle input 1 only  (variance {w1:.3f})")
    B.plot(g, g * x1, color="#238b45", lw=2.5, label=f"wiggle input 2 only  (variance {w2:.3f})")
    B.set_ylim(0, 1); B.set_xlabel("value of the wiggled input"); B.set_ylabel("f"); B.legend(frameon=False, fontsize=7, loc="upper left")
    B.set_title("f along the two lines through the dot", fontsize=9)
    m1, m2 = np.mean(s1), np.mean(s2)
    C.bar([0], [m1], color="#d94801", width=0.5); C.bar([0], [m2], bottom=[m1], color="#238b45", width=0.5)
    C.bar([1], [VAR], color="#08519c", width=0.5)
    C.set_xticks([0, 1]); C.set_xticklabels(["average wiggle of\ninput 1 + input 2", "variance of f"], fontsize=8)
    C.set_ylim(0, 0.075); C.set_yticks([]); C.set_title(f"after {len(s1)} dots: {m1+m2:.3f} vs {VAR:.3f}", fontsize=9)

if __name__ == "__main__":
    FuncAnimation(fig, draw, frames=60, repeat=False).save("es_wiggle.gif", writer=PillowWriter(fps=3))
