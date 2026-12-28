# Certificate for Theorem 9. F(x)=x^2 on [0,1], two bidders. Exact rational arithmetic, standard library only.
from fractions import Fraction as Q
from math import comb
W = [Q(n,10000) for n in (397,368,335,307,295,277,303,338,289,261,243,123)]  # w*q_k
A = [Q(k,20) for k in range(13)]                                              # piece ends 0 .. 3/5
TOT = sum(W); assert 0 < TOT < 1

# polynomials in (x,y): dict {(i,j): coefficient}
def P(*terms): 
    d={}
    for c,i,j in terms: d[(i,j)]=d.get((i,j),0)+Q(c)
    return d
def add(*ps):
    d={}
    for p in ps:
        for k,v in p.items(): d[k]=d.get(k,0)+v
    return d
def mul(p,q):
    d={}
    for (i,j),a in p.items():
        for (k,l),b in q.items(): d[(i+k,j+l)]=d.get((i+k,j+l),0)+a*b
    return d
def sc(c,p): return {k:c*v for k,v in p.items()}
def pw(p,n):
    r=P((1,0,0))
    for _ in range(n): r=mul(r,p)
    return r
X=P((1,1,0)); Y=P((1,0,1)); ONE=P((1,0,0))
def clipped(z,a,b,lo,hi):          # polynomial equal to clip(z,a,b) when z ranges over [lo,hi]
    if hi<=a: return P((a,0,0))
    if lo>=b: return P((b,0,0))
    assert a<=lo and hi<=b
    return z
def S_poly(xl,xr,yl,yr):
    """S(x,y) on the cell [xl,xr] x [yl,yr]: payoff of following minus payoff of the fixed bid 2y/3."""
    S=add(sc(Q(1,3),pw(X,3)), sc(-1,mul(add(X,sc(Q(-2,3),Y)),pw(Y,2))))       # usual payoffs: L(x,y)
    d=sc(Q(2,3),Y)
    for k,wk in enumerate(W):
        a,b=A[k],A[k+1]
        m=clipped(X,a,b,xl,xr)
        q=clipped(Y,a,b,yl,yr)
        p=clipped(d,a,b,Q(2,3)*yl,Q(2,3)*yr)
        def F(c):   # antiderivative in c of (x-c)(1+c^2)/2 - x^3/3
            return add(sc(Q(1,2),mul(X,c)), sc(Q(-1,4),pw(c,2)), sc(Q(1,6),mul(X,pw(c,3))),
                       sc(Q(-1,8),pw(c,4)), sc(Q(-1,3),mul(pw(X,3),c)))
        Aterm=add(F(m), sc(-1,F(P((a,0,0)))))
        Bterm=add(p,P((-a,0,0)), sc(Q(1,3),pw(q,3)), sc(Q(-1,3),pw(p,3)),
                  sc(-1,mul(pw(Y,2),add(q,P((-a,0,0))))))
        S=add(S, sc(wk/(b-a), add(Aterm, sc(-1,mul(add(X,sc(-1,d)),Bterm)))))
    return S

def bernstein_min_ok(p,xl,xr,yl,yr,stats,depth=0):
    """True if p>=0 on the box, shown by non-negative Bernstein coefficients after bisection."""
    a={}
    for (i,j),c in p.items():                      # substitute x=xl+(xr-xl)u, y=yl+(yr-yl)v
        for r in range(i+1):
            for s in range(j+1):
                a[(r,s)]=a.get((r,s),0)+c*comb(i,r)*xl**(i-r)*(xr-xl)**r*comb(j,s)*yl**(j-s)*(yr-yl)**s
    n=max(i for i,j in a); m=max(j for i,j in a)
    bad=False
    for k in range(n+1):
        for l in range(m+1):
            b=sum(Q(comb(k,i),comb(n,i))*Q(comb(l,j),comb(m,j))*a.get((i,j),0)
                  for i in range(k+1) for j in range(l+1))
            if b<0:
                if (k in (0,n)) and (l in (0,m)): raise SystemExit(('NEGATIVE corner',xl,xr,yl,yr,float(b)))
                bad=True; break
        if bad: break
    stats[0]+=1; stats[1]=max(stats[1],depth)
    if not bad: return True
    assert depth<60
    if (xr-xl)>=(yr-yl)*stats[2]:
        c=(xl+xr)/2
        return (bernstein_min_ok(p,xl,c,yl,yr,stats,depth+1) and bernstein_min_ok(p,c,xr,yl,yr,stats,depth+1))
    c=(yl+yr)/2
    return (bernstein_min_ok(p,xl,xr,yl,c,stats,depth+1) and bernstein_min_ok(p,xl,xr,c,yr,stats,depth+1))

# 1. Near the origin: x in [0,x1], y = r x with r in [0,3/2]; show S(x,rx)/x^2 >= 0.
x1=A[1]*Q(2,3)
S=S_poly(Q(0),x1,Q(0),A[1])                        # here y<=3x/2<=a1 and x<=a1
assert all(i+j>=2 for (i,j),c in S.items() if c)
R={}
for (i,j),c in S.items():
    if c: R[(i+j-2,j)]=R.get((i+j-2,j),0)+c        # variables (x,r)
st=[0,0,Q(1,10)]
assert bernstein_min_ok(R,Q(0),x1,Q(0),Q(3,2),st)
print('near origin: boxes',st[0],'depth',st[1])
# (for y > 3x/2 the fixed bid 2y/3 exceeds x, so S>0 there without computation)

# 2. Everywhere else: x in [x1,1], y in [0,1].
xs=sorted(set([x1,Q(1)]+[a for a in A if a>x1]))
ys=sorted(set([Q(0),Q(1)]+A+[Q(3,2)*a for a in A if Q(3,2)*a<1]))
st=[0,0,Q(1)]
for xl,xr in zip(xs,xs[1:]):
    for yl,yr in zip(ys,ys[1:]):
        assert bernstein_min_ok(S_poly(xl,xr,yl,yr),xl,xr,yl,yr,st)
print('elsewhere: cells',(len(xs)-1)*(len(ys)-1),'boxes',st[0],'depth',st[1])

# 3. Revenue. Price round with price c: c - (7/15) c^5. Usual round: 8/15.
ER=sum(wk*((b**2-a**2)/2-Q(7,90)*(b**6-a**6))/(b-a) for wk,a,b in zip(W,A,A[1:]))
rev=(1-TOT)*Q(8,15)+ER
print('price-round probability',TOT,'=',float(TOT))
print('revenue',rev,'=',float(rev))
print('share of usual revenue',float(rev/Q(8,15)))
assert rev/Q(8,15) < Q(83,100)
print('CERTIFIED')
