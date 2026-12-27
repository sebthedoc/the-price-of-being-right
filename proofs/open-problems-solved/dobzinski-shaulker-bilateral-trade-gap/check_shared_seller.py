"""Exact finite checks of the shared minimum seller theorem."""
from fractions import Fraction as Q
from random import Random
from itertools import product

rng = Random(271828)
def check(cols):
    # Each entry gives a buyer value and (normalized seller, welfare mass) pairs.
    B = list(cols)
    a = {b: cols[b][0][1] for b in B}
    M = max(a.values())
    P = sum(w for b in B for s,w in cols[b] if s)
    Y = lambda b,x: sum(w for s,w in cols[b] if 0<s<=x)
    r = lambda b,x: min(a[b]*x,(1-x)*Y(b,x))
    def choice(b,t):
        return max((r(b,x),x) for x,w in cols[b] if a[b]*x<=t)
    grid = sorted({a[b]*x for b in B for x,w in cols[b]})
    T = max(t for t in grid if sum(choice(b,t)[0] for b in B)>=t)
    h = min(b for b in B if a[b]==M)
    mass = {(b,b*x): w/b for b in B for x,w in cols[b]}
    S = {s for b,s in mass}
    assert len(S)==1+len(mass)-len(B)
    for first in (True,False):
        price = {}
        for b in B:
            c,x = choice(b,T)
            if first:
                price[b,0] = b*c/a[b]
            elif b>=h:
                price[b,0] = h
            for z,w in cols[b][1:]:
                if not first or z<=x:
                    price[b,b*z] = b*x if first else b
        assert all(s<=p<=b for (b,s),p in price.items())
        def buyer(b,d):
            return sum(w*(b-price.get((d,s),b)) for (i,s),w in mass.items() if i==b)
        def seller(s,d):
            return sum(w*(price.get((b,d),s)-s) for (b,j),w in mass.items() if j==s)
        assert all(buyer(b,b)>=buyer(b,d) for b,d in product(B,repeat=2))
        assert all(seller(s,s)>=seller(s,d) for s,d in product(S,repeat=2))
        loss = sum(w*(b-s) for (b,s),w in mass.items() if (b,s) not in price)
        if first:
            assert 2718282*loss <= 1000000*(M+P)
        else:
            assert loss<=sum(a.values())-M

for _ in range(500):
    cols = {}
    for i in range(rng.randrange(1,7)):
        b = Q(13**i)
        cols[b] = [(Q(x,12),Q(rng.randrange(1,60),rng.randrange(1,10)))
                   for x in [0]+sorted(rng.sample(range(1,12),rng.randrange(6)))]
    check(cols)
print("500 exact cases passed")
