"""The L-shaped instance, in exact rationals. High buyer value H=1.
Unnormalised masses: (seller 0, buyer H) has mass 1 (=y0)."""
from fractions import Fraction as Fr

def build(n, lam=Fr(1,1000), c=Fr(97,100), eta=None):
    eta = Fr(1, n**3) if eta is None else eta
    t = [c/n*(1+i*eta) for i in range(n)]            # t_1..t_n (0-based)
    b = [t[-1]/2*lam**(n-1-i) for i in range(n)]     # low buyer values
    G = [t[i]/b[i] for i in range(n)] + [Fr(1)]
    x = [G[i]-G[i+1] for i in range(n)]              # mass of (seller 0, buyer b_i)
    s, F = [t[0]], [Fr(1)]
    for i in range(n-1):
        oms = (1-s[i])*(1-t[i+1]-t[i]+lam*t[i+1])/(1-t[i])
        s.append(1-oms); F.append((1-t[i+1])/oms)
    y = [F[0]-1] + [F[j]-F[j-1] for j in range(1,n)] # mass of (seller s_j, buyer H); y[0]=0
    assert all(v>0 for v in x) and y[0]==0 and all(v>0 for v in y[1:])
    assert all(0<b[i]<b[i+1]<1 for i in range(n-1)) and all(0<s[i]<s[i+1]<1 for i in range(n-1))
    return b, x, s, y
