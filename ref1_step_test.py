# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Referee test of inequality (1), inequality (2) (exact expectation over the c_l,
rather than one choice), and the summation identity in proof.md section 2."""
import math, random, numpy as np
rng=np.random.default_rng(3)
def params(G):
    P={}
    for l in range(2,2*G+1):
        if all(l%q for q in range(2,l)):
            v=l
            while v<4*G*G: v*=l
            P[l]=v
    return P
worst=9
for G in range(2,40):
    P=params(G); assert len(P)<=G and all(4*p<=32*G**3 for p in P.values()) and max(P.values())<8*G**3
    assert sum(1/(p-1) for p in P.values())<=1/(2*G)
    for N in list(range(16*G**4,16*G**4+2*G))+[10**9+7,10**12+1]:
        M=-(-G*N//(G-1)); assert (M-N)*G>=M
        th=(1-1/(2*G))*N/M; assert 1-2/G<=th<1; worst=min(worst,th-(1-2/G))
print("(1) holds on all tested G,N; least margin",worst)
for G in (2,3,4):
  P=params(G)
  for t in range(20):
    N=int(rng.integers(50,400)); M=-(-G*N//(G-1))
    Ci=np.flatnonzero(rng.random(N)<rng.random()); E=np.union1d([0],np.flatnonzero(rng.random(5000)<rng.random()))
    H=lambda s:sum(1.0/x for x in s if x>=1)
    keep=np.ones(len(E))
    for p in P.values(): keep*=np.where(E%p==0,1.0,1-1/(p-1))   # P(z kept), c uniform in 1..p-1
    assert keep[0]==1
    inv=np.zeros(len(E))
    for j,z in enumerate(E):
        x=z*M+Ci; x=x[x>=1]; inv[j]=(1.0/x).sum()
    lhs=float((keep*inv).sum()); th=(1-1/(2*G))*N/M
    rhs=H(Ci)+th*len(Ci)/N*(H(E)-1)
    assert lhs>=rhs-1e-12,(lhs,rhs)
print("(2) holds in expectation on 60 random instances")
for t in range(10000):
    r=random.randint(2,6); th=random.random(); d=[random.random() for _ in range(r)]; s=sum(d); d=[x/s for x in d]
    h=[random.random()*20 for _ in range(r)]; b=(h[0]-1)/(1-th*d[0])
    a=sum(h[i]+th*d[i]*b for i in range(1,r)); assert abs(a-(sum(h)-1-(1-th)*b))<1e-8
print("summation identity ok")
for k in range(256,2000000,7):
    G=int(((k/16)**.25)+1e-12)
    while 16*(G+1)**4<=k: G+=1
    while 16*G**4>k: G-=1
    assert G>=2 and 2/G<=6*k**-.25+1e-12
print("Corollary 2 choice of G ok")
