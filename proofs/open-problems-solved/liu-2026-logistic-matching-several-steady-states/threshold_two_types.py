import math
def lp(x): return x+math.log1p(math.exp(-x)) if x>0 else math.log1p(math.exp(x))
def A(x): return 1/(1+math.exp(x)) if x<700 else 0.0
def nonmono(k,c,rb):
    prev=None
    for i in range(0,1201):
        w=0.6*i/1200
        a=A(k*(2*w-1))+A(k*(2*w-c))
        S=(lp(k*(1-2*w))+lp(k*(c-2*w)))/k
        if S<=0: break
        q=w/S; th=2*q+4*rb*a*q*q
        if prev is not None and th<prev*(1-1e-12): return True
        prev=th
    return False
for rb in (1,1.2,2):
    lo,hi=20.0,400.0
    for _ in range(14):
        m=(lo+hi)/2
        if any(nonmono(m,j/200,rb) for j in range(1,200)): hi=m
        else: lo=m
    print("r/delta",rb-1,"two equal masses, smallest f/s with 3 states ~",round(hi,2),flush=True)
