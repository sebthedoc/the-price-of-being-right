# Independent existence certificate, Pareto(alpha), N insiders (Gate, 28 Dec 2026).
import sys, numpy as np
from math import erfc, sqrt
from flint import arb, ctx
ctx.prec = 100
al, c, L, R1, R2, d = 1.84, 0.6, 12, 14, 34, float(sys.argv[2])
Ns = [int(sys.argv[1])]
rho = al/(al-1); Y1 = R2-8

def Phi_a(t): return (-t/arb(2).sqrt()).erfc()/2
def up(a):  return float(np.nextafter(float(a.mid()+a.rad()), np.inf))
def weights(d, K):          # P(k d < W < (k+1) d), k=-K..K-1, lower and upper doubles
    D = arb(d); P = [Phi_a(D*k) for k in range(-K, K+1)]
    lo = []; hi = []
    for a, b in zip(P, P[1:]):
        w = b-a; hi.append(up(w)); lo.append(max(0.0, -up(-w)))
    return np.array(lo), np.array(hi)

class G:
    def __init__(s, d):
        s.d = d; s.n0 = round(L/d); s.n = s.n0+round(R2/d); s.x = (np.arange(s.n+1)-s.n0)*d
        s.K = s.n+2; s.wlo, s.whi = weights(d, s.K); s.JY = round(Y1/d)
    def H(s, S):             # float root of G(y,m)=0 at y=0,d,...,Y1
        J = s.JY+1; lo = np.zeros(J)+1e-6; hi = np.zeros(J)+1e12
        idx = s.K + (np.arange(s.n)[None, :] - (s.n0+np.arange(J)[:, None]))
        W = s.whi[idx]
        for it in range(55):
            m = np.sqrt(lo*hi); f = np.minimum(S[None, :], m[:, None])
            v = (W*(f**-al*(rho*f-m[:, None]))).sum(1)
            lo = np.where(v > 0, m, lo); hi = np.where(v > 0, hi, m)
        return hi, W
    def g(s, H, tail):       # g at all grid x from upper values H(y_{j+1}) on [y_j,y_{j+1}]
        h = H[1:]
        full = np.convolve(h, s.whi)          # index i-j-1+K
        out = full[s.K - s.n0 - 1 + np.arange(s.n+1)]
        return out*(1+1e-11) + tail
    def A(s, g, N):
        x = s.x; n0 = s.n0; av = np.empty_like(g)
        av[n0] = g[n0]
        av[n0+1:] = np.cumsum(g[n0+1:])*s.d/x[n0+1:]
        av[:n0] = np.cumsum(g[1:n0+1][::-1])[::-1]*s.d/(-x[:n0])
        return (g/N + (1-1/N)*av)*(1+1e-11)
