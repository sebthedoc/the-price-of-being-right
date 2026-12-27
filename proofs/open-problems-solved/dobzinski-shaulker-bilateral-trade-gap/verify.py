"""Exact check: best welfare of ANY deterministic BIC ex-post-IR mechanism on the instance.
Uses only necessary conditions (RESULT.md, Lemma), so the returned ratio is a valid lower bound."""
import sys
from fractions import Fraction as Fr
from instance import build

def check(n, **kw):
    b,x,s,y = build(n, **kw)
    S  = sum(sj*yj for sj,yj in zip(s,y))
    opt = S + sum(bi*xi for bi,xi in zip(b,x)) + 1 + sum((1-sj)*yj for sj,yj in zip(s,y))
    X=[Fr(0)]*(n+1); A=[Fr(0)]*(n+1)                 # index n = "no low buyer trades"
    for i in range(n-1,-1,-1): X[i]=X[i+1]+x[i]; A[i]=A[i+1]+x[i]*b[i]
    # j = -1: no positive seller trades; j>=0: sellers up to index j trade (index 0 has mass 0, skipped)
    Y={-1:Fr(0)}; C={-1:Fr(0)}; ay=ac=Fr(0)
    for j in range(1,n): ay+=y[j]; ac+=(1-s[j])*y[j]; Y[j]=ay; C[j]=ac
    best=Fr(0); nrules=0
    for j in Y:
        for i in range(n+1):
            for z in (0,1):
                low = i<n
                if z:
                    ok = (not low) or j<0 or s[j]-b[i] <= Y[j]*(1-s[j]) + X[i]*b[i]
                else:
                    ok = (j<0 or (low and X[i]*b[i] >= s[j])) and ((not low) or (j>=0 and Y[j]*(1-s[j]) >= 1-b[i]))
                if ok:
                    nrules+=1; best=max(best, S+z+A[i]+C[j])
    return opt/best, nrules

LN2_UP = Fr(69314719,10**8)      # ln 2 = 0.693147180559...
if __name__=="__main__":
    for n in [int(a) for a in sys.argv[1:]] or [30,40,50,100]:
        r,k = check(n)
        print(f"n={n:4d} support={2*n:4d} ratio={float(r):.8f} beats 1+ln2/2: {r > 1+LN2_UP/2}  (limit 1+1/e=1.36787944)")
