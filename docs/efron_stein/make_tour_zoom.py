"""Efron-Stein with the shortest tour, zoomed in.  n random points in the unit square, f = exact shortest closed tour (Held-Karp).
One point alone is swept over the square (snake path); f barely changes on the true scale, so a second, zoomed axis shows the wiggle.
Run: python3 -I make_tour_zoom.py"""
import numpy as np, io, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tour_heuristic import solve_best
n = 60; rng = np.random.default_rng(7)
def tour(P,want=False):
    L,t=solve_best(P)
    return (L,list(t[:-1])) if want else L
S=8; pos=(np.arange(S)+.5)/S
path=[(pos[b if a%2==0 else S-1-b],pos[a]) for a in range(S) for b in range(S)]   # snake
def sweep(P,i):
    Q=P.copy(); out=[]
    for x,y in path: Q[i]=(x,y); out.append(tour(Q,True))
    return out
# reference
fs=[];es=[]
for _ in range(120):
    P=rng.random((n,2)); f0=tour(P); fs.append(f0); t=0
    idx=rng.choice(n,12,replace=False)
    for i in idx:
        Q=P.copy(); Q[i]=rng.random(2); t+=(f0-tour(Q))**2
    es.append(.5*t*n/12)
VAR,ES=float(np.var(fs)),float(np.mean(es)); print(f"Var {VAR:.4f} ES {ES:.4f} ratio {ES/VAR:.2f} mean {np.mean(fs):.2f}",flush=True)
P=rng.random((n,2))
cand=rng.choice(n,14,replace=False)
S0=path; path=[(pos[b if a%2==0 else 4-b] if False else x,y) for x,y in S0[::1]]
vv=[]
for i in cand:
    vv.append(np.var([r[0] for r in sweep(P,i)]))
vv=np.array(vv); segs=[int(cand[np.argmax(vv)]),int(cand[np.argmin(vv)])]; print("wiggles",np.round(vv*1e3,2),segs,flush=True)
data=[sweep(P,i) for i in segs]
BG,INK,BLUE,WARM,GREY="#f4f8fb","#1f2a37","#2f5d8a","#e4572e","#9aa7b5"
plt.rcParams.update({"figure.facecolor":BG,"axes.facecolor":BG,"text.color":INK,"axes.labelcolor":INK,"xtick.color":INK,"ytick.color":INK})
Lall=[r[0] for d in data for r in d]; L0=np.mean(Lall)
frames=[]
for s,i in enumerate(segs):
    d=data[s]; fv=np.array([r[0] for r in d]); w=fv.var()
    for k in range(len(d)):
        fig=plt.figure(figsize=(12.5,5.4),dpi=70); gs=fig.add_gridspec(2,3,width_ratios=[1.1,1.3,.7],height_ratios=[1,2.3])
        A=fig.add_subplot(gs[:,0]); T=fig.add_subplot(gs[0,1]); Z=fig.add_subplot(gs[1,1]); C=fig.add_subplot(gs[:,2])
        Q=P.copy(); Q[i]=path[k]; L,t=d[k]; T_=np.array(t+[t[0]])
        A.plot(Q[T_,0],Q[T_,1],"-",color=BLUE,lw=1.8); A.plot(Q[:,0],Q[:,1],"o",color=INK,ms=3)
        A.plot(*[ [p] for p in path[k]],"o",color=WARM,ms=13,zorder=5)
        A.plot([p[0] for p in path[:k+1]],[p[1] for p in path[:k+1]],"-",color=WARM,lw=.6,alpha=.5)
        A.set_xlim(0,1);A.set_ylim(0,1);A.set_aspect("equal");A.set_xticks([]);A.set_yticks([])
        A.set_title(f"move the orange point over the square,\nothers fixed: near-optimal tour length f = {L:.3f}",fontsize=10)
        T.plot(range(k+1),fv[:k+1],color=WARM,lw=2); T.set_xlim(0,len(d)-1); T.set_ylim(0,L0*1.15); T.set_xticks([]); T.set_ylabel("f")
        T.set_title("true scale (from 0): f looks constant",fontsize=10); 
        Z.plot(range(k+1),fv[:k+1],color=WARM,lw=2); Z.plot([k],[fv[k]],"o",color=WARM)
        Z.set_xlim(0,len(d)-1); pad=(fv.max()-fv.min())*.15+1e-9; Z.set_ylim(fv.min()-pad,fv.max()+pad); Z.set_xticks([])
        Z.set_title(f"zoomed in ×{L0*1.15/(fv.max()-fv.min()+2*pad):.0f}: the wiggle of f",fontsize=10)
        Z.set_xlabel("position of the orange point along its sweep →"); Z.set_ylabel("f (zoomed)"); Z.text(.02,.95,f"this point's wiggle (variance of f) = {w*1e3:.2f} ×10⁻³",transform=Z.transAxes,va="top",fontsize=10)
        C.bar([0],[ES],color=WARM,width=.5); C.bar([1],[VAR],color=BLUE,width=.5)
        C.text(0,ES*1.02,f"{ES*1e3:.0f}",ha="center"); C.text(1,VAR*1.02,f"{VAR*1e3:.0f}",ha="center")
        C.set_xticks([0,1]); C.set_xticklabels(["sum of all 60 points'\nwiggles (average)","variance\nof f"],fontsize=9); C.set_yticks([]); C.set_ylim(0,ES*1.25)
        C.set_title("Efron–Stein: left ≥ right",fontsize=10); C.text(.5,-.2,"units: 10⁻³ (length)²",transform=C.transAxes,ha="center",fontsize=8)
        for ax in (T,Z,C):
            for sp in ("top","right"): ax.spines[sp].set_visible(False)
        fig.suptitle("Shortest tour through 60 random points: moving one point barely changes the length;\nEfron–Stein adds up those small changes to bound the variance",fontsize=12.5,fontweight="bold",y=.98)
        fig.tight_layout(rect=(0,0,1,.89)); b=io.BytesIO(); fig.savefig(b,format="png"); plt.close(fig); frames.append(Image.open(b).convert("RGB"))
pal=frames[len(frames)//2].quantize(colors=32,method=Image.MEDIANCUT)
im=[f.quantize(palette=pal,dither=Image.NONE) for f in frames]
im[0].save("es_tour_zoom.gif",save_all=True,append_images=im[1:],duration=[120]*len(im),loop=0,optimize=True)
print(len(im),"frames")
