# Independent non-existence certificate, all N>=2 (Gate). usage: non.py alpha a d
import sys, numpy as np
from flint import arb, ctx
from scipy.special import log_ndtr
ctx.prec = 80
al, a, d = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
rho = al/(al-1); L, R, Ry = 12.0, float(sys.argv[4]), 40.0
n0 = round(L/d); n = n0+round(R/d); x = (np.arange(n+1)-n0)*d; JY = round(R/d)
def Phi_a(t): return (-t/arb(2).sqrt()).erfc()/2
up = lambda v: float(np.nextafter(float(v.mid()+v.rad()), np.inf))
nJ = round(Ry/d); K = nJ+n+2
P = [Phi_a(arb(d)*k) for k in range(-K, K+1)]
whi = np.array([up(q-p) for p, q in zip(P, P[1:])]); wlo = np.array([max(0.0, -up(p-q)) for p, q in zip(P, P[1:])])
del P
E = 1e-10
m_a = min(1.0, float(Phi_a(arb(-a)).mid()))     # average of P(W<-s) over [0,a] >= P(W<-a)
s = np.linspace(0, a, 2001)[1:]
m_a = np.exp(log_ndtr(-s)).mean()*(1-E)          # right sums: lower bound for a decreasing function
# start bounds per cell [x_i, x_{i+1}]
lo = np.where(x[:-1] >= -a-1e-12, 1.0, 0.5*a/np.abs(x[:-1]).clip(1e-9))*(1-E)
yr = np.arange(nJ+1)*d
Uh = rho*np.exp(-log_ndtr(-a-yr)/al)*(1+E)      # bound for h/D at y>0 (increasing in y)
neg = 1/(0.5*m_a)*(1+E)                           # bound for h/D at y<0
def conv(h, w, idx):   # sum_j h_j w_{idx_i - j - 1}
    full = np.convolve(h, w); return full[K-1+idx]
def gbounds(hlo, hhi):
    ii = np.arange(n+1)-n0
    gl = conv(hlo, wlo, ii)*(1-E)
    negpart = neg*np.array([up(Phi_a(arb(-float(t)))) for t in x])
    gh = (conv(hhi, whi, ii) + negpart)*(1+E) + 1e-25
    return gl, gh
def averages(gl, gh):
    al_ = np.empty(n+1); ah = np.empty(n+1)
    al_[n0] = gl[n0]; ah[n0] = gh[n0]
    pos = x[n0+1:]
    al_[n0+1:] = np.cumsum(gl[n0:n])*d/pos*(1-E); ah[n0+1:] = np.cumsum(gh[n0+1:])*d/pos*(1+E)
    al_[:n0] = np.cumsum(gl[:n0][::-1])[::-1]*d/(-x[:n0])*(1-E); ah[:n0] = np.cumsum(gh[1:n0+1][::-1])[::-1]*d/(-x[:n0])*(1+E)
    Fl = np.minimum(0.5*gl+0.5*al_, al_); Fh = np.maximum(0.5*gh+0.5*ah, ah)   # N=2 and N=inf
    return Fl, Fh
g0 = conv(Uh[1:], whi, np.arange(n+1)-n0); g0 = (g0 + neg*0.5)*(1+E)
U0 = np.where(x[1:] <= -a+1e-12, 1.0, (g0 + neg)[np.maximum(np.arange(1, n+1), n0)])
hi = U0.copy()
for i in range(n):
    if x[i+1] <= -a+1e-12: hi[i] = 1.0
hl = np.ones(nJ)*0; hh = Uh[1:].copy()
B = round(10/d)
def roots(js, lower):
    res = np.empty(len(js))
    for c0 in range(0, len(js), 200):
        J = js[c0:c0+200]; idx = (n0+J)[:, None] + np.arange(-B, B)[None, :]
        inside = (idx >= 0) & (idx < n); ic = np.clip(idx, 0, n-1)
        l = lo[ic]; u = hi[ic]; k = K + np.arange(-B, B)
        wl = wlo[k][None, :]; wh = whi[k][None, :]
        left = idx < 0; right = idx >= n
        lastlo = lo[-1]
        a_ = np.full(len(J), 1e-40); b_ = np.full(len(J), 1e60)
        def val(m):
            mm = m[:, None]; top = (rho-1)*mm**(1-al)
            if lower:
                p1 = l**-al*(rho*l-mm); p2 = np.where(u < 1e200, u**-al*(rho*u-mm), 0.0)
                v = np.minimum(p1, p2) - 1e-12*(l**-al*(rho*l+mm))
                # right of the grid: f >= last lower bound, unbounded above
                vr = np.minimum(lastlo**-al*(rho*lastlo-mm), 0)
                v = np.where(right, vr, v)
                v = np.where(left, 0, v)
                t = np.where(v > 0, v*wl, v*wh).sum(1)
                # left of the grid (u<-L): f >= a/(2|u|)
                t -= m*(2/a)**al*1e-29
                return t - 1e-18*m
            else:
                f = np.clip(mm, l, u); p = f**-al*(rho*f-mm) + 1e-12*(f**-al*(rho*f+mm))
                p = np.where(left | right, top, p)
                t = np.where(p > 0, p*wh, p*wl).sum(1)
                return t + 2e-23*top[:, 0]
        for it in range(200):
            m = np.sqrt(a_*b_); v = val(m)
            a_ = np.where(v > 0, m, a_); b_ = np.where(v > 0, b_, m)
        assert not np.isnan(val(np.sqrt(a_*b_))).any(); res[c0:c0+200] = a_*(1-1e-9) if lower else np.where(b_ > 1e59, np.inf, b_*(1+1e-9))
    return res
js = np.arange(JY+1)
for it in range(60):
    low = roots(js, True); high = roots(js, False)
    hl[:JY] = np.maximum(hl[:JY], low[:JY]); hl[JY:] = np.maximum(hl[JY:], low[JY])
    hh[:JY] = np.minimum(hh[:JY], high[1:])
    gl, gh = gbounds(hl, hh); Fl, Fh = averages(gl, gh)
    lo = np.maximum(lo, Fl[:-1]); hi = np.minimum(hi, Fh[1:])
    bad = lo > hi
    if it % 5 == 0 or bad.any():
        print(it, 'max lo/hi', float((lo/hi).max()), 'at', float(x[np.argmax(lo/hi)]), flush=True)
    if bad.any(): print('NO EQUILIBRIUM certified: alpha', al, 'a', a, 'd', d); break
