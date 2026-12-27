"""Exact (Fraction) check of U_B <= 4/3 max(U_S,U_C,U_N); also the ratio without N."""
from fractions import Fraction as F
from itertools import product
import random

def laws(p1,p0,m01,m10,t):
    """(Pr(s_t=1), Pr(s_t=0), Pr(empty)) given omega=1 and omega=0, forward chain."""
    out=[]
    for a,b in ((F(1),F(0)),(F(0),F(1))):
        for _ in range(t):
            a,b = a*p1*(1-m10)+b*p0*m01, a*p1*m10+b*p0*(1-m01)
        out.append((a,b,1-a-b))
    return out

def utils(th,d1,d0):
    W=[(th*x,(1-th)*y) for x,y in zip(d1,d0)]
    val=lambda g: sum(w[0] if gi else w[1] for w,gi in zip(W,g))
    UB=max(val(g) for g in product((0,1),repeat=3))          # all 8 decision rules
    US=val((1,1,0))
    UC=val((1,0,1)) if th>F(1,2) else val((1,0,0)) if th<F(1,2) else (val((1,0,1))+val((1,0,0)))/2
    UN=max(th,1-th)
    return UB,US,UC,UN

best=[F(0),F(0)]; arg=[None,None]; n=0
def test(th,p1,p0,m01,m10,t):
    global n
    if p1<p0 or m01+m10>1: return
    UB,US,UC,UN=utils(th,*laws(p1,p0,m01,m10,t)); n+=1
    r=UB/max(US,UC,UN); r2=UB/max(US,UC)
    assert 3*r<4 or (3*r==4 and th==F(1,2)), (th,p1,p0,m01,m10,t,r)
    for i,x in enumerate((r,r2)):
        if x>best[i]: best[i]=x; arg[i]=tuple(map(str,(th,p1,p0,m01,m10,t)))

G=[F(i,12) for i in range(13)]
for th,p1,p0,m,t in product(G,G,G,[F(i,12) for i in range(7)],(1,2,3,5)):
    test(th,p1,p0,m,m,t)
random.seed(1)
R=lambda: F(random.randint(0,200),200)
for _ in range(200000):
    p,q=sorted((R(),R()),reverse=True)
    test(R(),p,q,R(),R(),random.randint(1,8))
print("instances",n)
print("max with N   :",best[0],float(best[0]),arg[0])
print("max without N:",best[1],float(best[1]),arg[1])
print("near-extremal for t=1..10 (th just above 1/2, p1=1, mu=0, p0^t ~ 1/2):")
for t in range(1,11):
    p0=F(round(0.5**(1/t)*10**6),10**6); th=F(1,2)+F(1,10**6)
    UB,US,UC,UN=utils(th,*laws(F(1),p0,F(0),F(0),t)); print(t,float(UB/max(US,UC,UN)))
