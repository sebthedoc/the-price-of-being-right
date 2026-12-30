from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
def solve(M,b):
    n=len(b); A=[r+[v] for r,v in zip(M,b)]
    for c in range(n):
        p=next(i for i in range(c,n) if A[i][c]); A[c],A[p]=A[p],A[c]
        A[c]=[x/A[c][c] for x in A[c]]
        for i in range(n):
            if i!=c and A[i][c]: A[i]=[x-A[i][c]*y for x,y in zip(A[i],A[c])]
    return [A[i][n] for i in range(n)]
for n in range(4,9):
    a=F(1,2) if n%2==0 else F(2); w=a**-(n-2)
    m=[(-1)**k*(1-w*a**k) for k in range(1,n-1)]+[F(0)]
    for R,den in [(3,4),(6,4),(10,4),(8,8),(20,4),(3,16),(2,32),(1,64)]:
        s=np.arange(1,int(R*den)+1)/den; xs=np.linspace(0,R,2000)
        H=np.array([np.maximum(s-x,0)**(n-1) for x in xs]); A=np.array([s**k for k in range(1,n)])
        r=linprog(np.ones(2*len(s)),A_ub=np.c_[-H,H],b_ub=np.zeros(len(xs)),A_eq=np.c_[A,-A],b_eq=[float(v) for v in m],bounds=(0,None),method='highs')
        if r.status: continue
        d=r.x[:len(s)]-r.x[len(s):]; atoms=[F(int(round(v*den)),den) for v,x in zip(s,d) if abs(x)>1e-7]
        if len(atoms)!=n-1: print(n,R,den,len(atoms)); continue
        D=solve([[t**k for t in atoms] for k in range(1,n)],m)
        # full exact measures: difference Y-X
        diff={-a:w, F(-1):F(-1)}
        for t,v in zip(atoms,D): diff[t]=diff.get(t,0)+v
        diff[F(0)]=diff.get(F(0),0)-sum(diff.values())
        mom=[sum(v*t**k for t,v in diff.items()) for k in range(1,n)]
        H_=lambda x: sum(v*(t-x)**(n-1) for t,v in diff.items() if t>x)
        xs2=[F(i,200) for i in range(-800,int(R)*200+200)]
        mn=min(H_(x) for x in xs2)
        if mn<0: continue
        print('n',n,'a',a,'w',w,'upper',dict(zip(map(str,atoms),map(str,D))),'moments',[str(v) for v in mom],'minH',mn,'H0',H_(F(0)),'H(-inf)',H_(F(-100)));break
    else: print('n',n,'none')
