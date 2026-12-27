"""Independent check of the reduction: enumerate EVERY deterministic allocation on the support of
small L-shaped instances and solve all BIC + ex-post-IR constraints as an LP in the prices (HiGHS).
No thresholds or lemma assumed. Also random L-shaped instances versus the bound 1+1/e."""
import itertools, random, math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from instance import build

def best_mech(cells):                                # cells: (seller value, buyer value, mass)
    order = sorted(range(len(cells)), key=lambda k: -sum(cells[k2][2]*0 for k2 in range(1)))
    N=len(cells)
    base=sum(m*s for s,b,m in cells)
    gains=[m*(b-s) for s,b,m in cells]
    masks=sorted(range(1<<N), key=lambda M:-sum(gains[k] for k in range(N) if M>>k&1))
    idx={(s,b):k for k,(s,b,m) in enumerate(cells)}
    for M in masks:
        tr=[M>>k&1 for k in range(N)]
        A=[];r=[]
        def util(side, own, rep):
            """coefficients,const of expected utility of type `own` reporting `rep`"""
            co=np.zeros(N); c=0.0
            for s,b,m in cells:
                mine,other=(s,b) if side=='s' else (b,s)
                if mine!=own: continue
                key=(rep,other) if side=='s' else (other,rep)
                k=idx.get(key)
                t = k is not None and tr[k]          # no trade off the support (most lenient)
                if side=='s':
                    if t: co[k]+=m
                    else: c+=m*own
                elif t: co[k]-=m; c+=m*own
            tot=sum(m for s,b,m in cells if (s if side=='s' else b)==own)
            return co/tot, c/tot
        for side,pos in (('s',0),('b',1)):
            types={c[pos] for c in cells}
            for own,rep in itertools.permutations(types,2):
                c1,k1=util(side,own,own); c2,k2=util(side,own,rep)
                A.append(c2-c1); r.append(k1-k2)
        bounds=[(s,b) if tr[k] else (0,0) for k,(s,b,m) in enumerate(cells)]
        if any(tr[k] and cells[k][0]>cells[k][1] for k in range(N)): continue
        res=linprog(np.zeros(N),A_ub=np.array(A),b_ub=np.array(r)+1e-11,bounds=bounds,method="highs")
        if res.status==0:
            return base+sum(gains[k] for k in range(N) if tr[k]), base+sum(gains)

def cells_of(b,x,s,y):
    c=[(0.0,float(bi),float(xi)) for bi,xi in zip(b,x)]+[(0.0,1.0,1.0)]
    c+=[(float(sj),1.0,float(yj)) for sj,yj in zip(s,y) if yj>0]
    tot=sum(m for *_,m in c)
    return [(a,b_,m/tot) for a,b_,m in c]

if __name__=="__main__":
    from verify import check
    for n,c in [(2,Fr(1,2)),(3,Fr(3,4)),(4,Fr(9,10)),(5,Fr(9,10)),(6,Fr(9,10))]:
        kw=dict(n=n,lam=Fr(1,3),c=c,eta=Fr(1,20))
        w,o=best_mech(cells_of(*build(**kw)))
        r,_=check(**kw)
        print(f"n={n}: brute force over 2^{2*n} allocations ratio={o/w:.8f}  verify.py ratio={float(r):.8f}")
        assert o/w >= float(r)-1e-7
    random.seed(1); worst=0
    for trial in range(1500):
        nl,ns=random.randint(1,4),random.randint(1,4)
        b=sorted(math.exp(random.uniform(-6,-0.05)) for _ in range(nl))
        s=sorted(random.random() for _ in range(ns))
        c=[(0.0,v,math.exp(random.uniform(-4,3))) for v in b]+[(0.0,1.0,1.0)]+[(v,1.0,math.exp(random.uniform(-4,1))) for v in s]
        tot=sum(m for *_,m in c); c=[(a,v,m/tot) for a,v,m in c]
        w,o=best_mech(c); worst=max(worst,o/w)
    print(f"random L-shaped instances: max ratio {worst:.6f} <= 1+1/e = {1+1/math.e:.6f}")
    assert worst<=1+1/math.e+1e-7
