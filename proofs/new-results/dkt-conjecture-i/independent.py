"""One-sided certificate. Exact rationals except padded correctly rounded
Decimal ln/exp on positive integer bases and integer square root enclosures.
Run with standard Python 3, assertions enabled."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from math import isqrt
from fractions import Fraction as Q
getcontext().prec = 115
assert __debug__
scale = 10**95

def up(x):
    return Q(-((-x.numerator * scale)//x.denominator),scale)

def root(x):
    return Q(1+isqrt(x.numerator*scale**2//x.denominator),scale)

def power(n, a):
    """Upper bound for n ** rational a, n positive integer."""
    value = D(n).ln()
    log_bound = value.next_plus() if a>=0 else value.next_minus()
    x = a*Q(log_bound)
    ctx = getcontext().copy()
    ctx.rounding = ROUND_CEILING
    upper = ctx.divide(D(x.numerator),D(x.denominator))
    return up(Q(upper.exp().next_plus()))

def fmt(x):
    return format(D(x.numerator)/D(x.denominator),'.19E')

def verify(n):
    v=Q(1,n)
    b=1+v
    r=b/5
    h=4*n
    z=up(power(h,r)*(v+power(h,-b))/b)
    assert 0<z<1 and r<Q(1,2)
    # sum_{i>=2} i z^i and bound for the higher contact terms
    higher=up(r*z*z*(2-z)/(1-z)**2)
    val=r*v/b+higher
    error=up(power(h,r)*r*z*(2-z)/(1-z)**2)
    assert 2*val<r
    rad=root(val/(r-val))
    left,right=1/(1+rad),1/(1-rad)
    curv=(r-val)/right**2
    # Search a rational contact cutoff independently in steps of .00001.
    assert left>r and 2*curv*left<1
    lo,hi=0,int(r*100000)
    while hi-lo>1:
        k=(hi+lo)//2
        x=Q(k,100000)
        if curv*(left-x)**2+x>r+error:
            hi=k
        else:
            lo=k
    x=Q(hi,100000)
    slope=1-2*right*(r+error)/(left-x)**2
    assert 0<x<r and curv*(left-x)**2+x>r+error and slope>0
    start=r
    for _ in range(3):
        width=root(r*power(h,r-start)*z/((1-z)**2*curv))
        start=left-width
        assert start>r
    a=(v+2*width)/r
    d=2*width/r
    k=1//a
    assert k>=2 and k*a<=1
    # z2 = 2^(5+d) n^(a-4), z3 = n (2/n)^(5/b)
    ratio=up(power(2,5+d)*power(n,a-4))
    ratio3=up(n*power(2,5/b)*power(n,-5/b))
    ratio_m=Q(3125,256)*v**4
    assert 0<max(ratio,ratio3,ratio_m)<1
    # Starting at min(k,12) only increases the tail.
    j=min(12,k)
    tail=up(ratio**j*((1+(a+d)*j)*(1-ratio)+(a+d)*ratio)/(1-ratio)**2)
    price=r/b**2-ratio3/(1-ratio3)/(1-2*v)
    assert price>0
    coeff=v**4/2+ratio_m**2/(10*(1-ratio_m))+tail
    det=coeff**2*b/(4*price)
    # Positive sign sums 1,3,5 with multiplicities 10,5,1.
    kink=Q(10+15+5,32)*n/Q((n+1)**5)
    t=(1-r)*kink
    service=t*kink/2
    gap=service-det
    assert 0<t<r and gap>0
    print('n',n,'cutoff',x,'slope',fmt(slope),'K lower',k,'tail <=',fmt(tail))
    print('det',fmt(det),'service',fmt(service),'gap',fmt(gap),'t',fmt(t))
    # A printable rigorous lower endpoint (rounded down).
    print('gap >', (gap*10**35).__floor__(), 'x 10^-35')
for n in (135,150,1000):
    verify(n)
