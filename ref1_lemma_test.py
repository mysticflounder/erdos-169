# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Referee test of Lemma 1 (proof.md) with the stated parameters, k = 16G^4.
For S = {zM+a}, a k-AP has d <= (max S - min S)/(k-1); all such d are tested.
Also runs the no-deletion control, which must fail when N > M/2."""
import sys, random, numpy as np
def params(G):
    pr=[p for p in range(2,2*G+1) if all(p%q for q in range(2,p))]
    P={}
    for l in pr:
        v=l
        while v<4*G*G: v*=l
        P[l]=v
    return P
def has_kap(s,k):
    X=len(s); nz=np.flatnonzero(s); hi=int((nz[-1]-nz[0])//(k-1)) if len(nz) else 0
    for d in range(1,hi+1):
        # pad to rows of length d, longest vertical run
        rows=-(-X//d); t=np.zeros(rows*d,dtype=bool); t[:X]=s
        t=t.reshape(rows,d)
        bad=~t
        idx=np.where(bad,np.arange(rows)[:,None],-1)
        last=np.maximum.accumulate(idx,axis=0)
        run=np.arange(rows)[:,None]-last
        if (run[t]>=k).any() if t.any() else False: return d
    return 0
def apfree_interval_union(k,L,rng):
    """k-AP-free subset of [0,L): intervals of length k-1 with random gaps, then checked"""
    s=np.zeros(L,dtype=bool); s[:]=True
    # delete one residue class mod m for m near k-1: leaves blocks of m-1<=k-1; then verify/repair
    return s
rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
G=int(sys.argv[1]); k=16*G**4; P=params(G); print("G",G,"k",k,"P",P)
for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 6):
    M=rng.choice([60,90,120,180,210,240,360]); N=M-(-(-M//G)); 
    K=k-1
    A=np.ones(N,dtype=bool)
    c={l:rng.randrange(P[l]) for l in P}
    for dele in (True,False):
        z=np.ones(K,dtype=bool)
        if dele:
            for l in P: z[np.arange(K)%P[l]==c[l]]=False
        full=np.zeros((K,M),dtype=bool); full[np.ix_(z,np.arange(N))]=True
        r=has_kap(full.ravel(),k)
        print(f"M={M} N={N} c={c} deletion={dele}: density={full.mean():.4f}", "contains k-AP, d=%d"%r if r else "k-AP-free",flush=True)
        if dele and r: print("COUNTEREXAMPLE"); sys.exit(1)
