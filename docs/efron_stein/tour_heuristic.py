"""Near-optimal tour: best of 16 nearest-neighbour starts, each polished by 2-opt and Or-opt."""
import numpy as np, time
def nn_tour(D):
    n=len(D); t=[0]; seen=np.zeros(n,bool); seen[0]=True
    for _ in range(n-1):
        d=D[t[-1]].copy(); d[seen]=np.inf; j=int(np.argmin(d)); t.append(j); seen[j]=True
    return np.array(t)
def length(D,t): return D[t,np.roll(t,-1)].sum()
def two_opt(D,t):
    n=len(t)
    while True:
        a=t; b=np.roll(t,-1)
        # delta for reversing segment between i+1..j : D[a_i,a_j]+D[b_i,b_j]-D[a_i,b_i]-D[a_j,b_j]
        dl=D[a[:,None],a[None,:]]+D[b[:,None],b[None,:]]-D[a,b][:,None]-D[a,b][None,:]
        dl=np.triu(dl,2); dl[0,n-1]=0
        k=np.argmin(dl); i,j=divmod(k,n)
        if dl[i,j]>-1e-12: return t
        t=np.concatenate([t[:i+1],t[i+1:j+1][::-1],t[j+1:]])
def or_opt(D,t):
    n=len(t); improved=True
    while improved:
        improved=False
        for seg in (1,2,3):
            for s in range(n):
                idx=[(s+k)%n for k in range(seg)]
                if len(set(idx))<seg: continue
                tt=np.roll(t,-s); S=tt[:seg]; R=tt[seg:]
                p,nx=R[-1],R[0]
                rem=D[p,S[0]]+D[S[-1],nx]-D[p,nx]
                a=R; b=np.roll(R,-1)
                add1=D[a,S[0]]+D[S[-1],b]-D[a,b]; add2=D[a,S[-1]]+D[S[0],b]-D[a,b]
                add1[-1]=np.inf; add2[-1]=np.inf  # (a=last,b=first is the original gap)
                m1,m2=add1.argmin(),add2.argmin()
                if min(add1[m1],add2[m2])<rem-1e-12:
                    if add1[m1]<=add2[m2]: m,SS=m1,S
                    else: m,SS=m2,S[::-1]
                    t=np.concatenate([R[:m+1],SS,R[m+1:]]); improved=True
    return t
def solve(P):
    D=np.linalg.norm(P[:,None]-P[None],axis=2); t=nn_tour(D)
    for _ in range(3):
        t=two_opt(D,t); t2=or_opt(D,t)
        if length(D,t2)>=length(D,t)-1e-12: break
        t=t2
    return length(D,t),np.concatenate([t,[t[0]]])

def nn_from(D,s):
    n=len(D); t=[s]; seen=np.zeros(n,bool); seen[s]=True
    for _ in range(n-1):
        d=D[t[-1]].copy(); d[seen]=np.inf; j=int(np.argmin(d)); t.append(j); seen[j]=True
    return np.array(t)
def solve_best(P,R=16):
    D=np.linalg.norm(P[:,None]-P[None],axis=2); best=(np.inf,None)
    for s in range(R):
        t=nn_from(D,s*len(P)//R)
        for _ in range(3):
            t=two_opt(D,t); t2=or_opt(D,t)
            if length(D,t2)>=length(D,t)-1e-12: break
            t=t2
        L=length(D,t)
        if L<best[0]: best=(L,t)
    return best[0],np.concatenate([best[1],[best[1][0]]])
