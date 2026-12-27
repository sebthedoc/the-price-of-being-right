"""Gate numerics, independent of the author's code: N=1, alpha=3, sigma=1, and the constant of Theorem B."""
import numpy as np
from math import erf, sqrt, pi, exp, log
rng = np.random.default_rng(1228)
alpha = 3.0; rho = alpha/(alpha-1); dx = 0.02
W = np.arange(-400, 401)*dx; qw = np.exp(-W**2/2); qw /= qw.sum()

def student_tail(v):            # P(T3 > v) and E[T3 1{T3>v}]
    t = v/sqrt(3)
    surv = 0.5 - (np.arctan(t) + t/(1+t*t))/pi
    phi = (sqrt(3)/pi)/(1+t*t)
    return surv, phi

def parts(F, law, pos):
    if law == 'pareto':
        F = np.maximum(F, 1+1e-12)
        if pos: return rho*F**(1-alpha), F**(-alpha)
        return rho*(1-F**(1-alpha)), 1-F**(-alpha)
    S, P = student_tail(F)
    if pos: return P, S
    return -P, 1-S              # E[V 1{V<=v}] = -E[V 1{V>v}]

def solve(law, L=14.0, R=14.0, iters=400):
    x = np.arange(-int(L/dx), int(R/dx)+1)*dx
    F = 1+(rho-1)*0.5*(1+np.tanh(x)) + np.exp(.4*np.maximum(x, 0))-1 if law == 'pareto' else np.sinh(.5*x)
    ext = np.arange(x[0]-8, x[-1]+8+dx/2, dx)
    for it in range(iters):
        slope = log(F[-1]/F[-51])/(50*dx)
        Fe = np.interp(ext, x, F)
        hi = ext > x[-1]; Fe[hi] = F[-1]*np.exp(slope*(ext[hi]-x[-1]))
        if law == 'student':
            lo = ext < x[0]; Fe[lo] = -(-F[0])*np.exp(slope*(x[0]-ext[lo]))
        def h(pos):
            a, b = parts(Fe, law, pos)
            return np.convolve(a, qw, 'same')/np.convolve(b, qw, 'same')
        hp, hm = h(True), h(False)
        hv = np.where(ext > 0, hp, hm); hv[np.abs(ext) < dx/2] = ((hp+hm)/2)[np.abs(ext) < dx/2]
        new = np.interp(x, ext, np.convolve(hv, qw, 'same'))
        err = np.max(np.abs(new-F)/(1+np.abs(F))); F = new
        if err < 1e-10: break
    return x, F, ext, hv, it, err, slope

for law in ('pareto', 'student'):
    x, F, ext, hv, it, err, slope = solve(law)
    predicted = sqrt(log(rho)/(alpha-1))
    print(law, 'iterations', it, 'residual %.1e' % err, 'growth %.5f predicted %.5f' % (slope, predicted),
          'monotone', bool(np.all(np.diff(F) > 0)))
    # simulate the game: V from the law, X = F^{-1}(V), Z normal; compare E[V | X+Z >= y] with h(y)
    s = np.zeros(4); s2 = np.zeros(4); n = np.zeros(4); ys = (0.5, 1.0, 3.0, 5.0)
    out = 0
    for _ in range(40):
        m = 10**6
        V = rng.pareto(alpha, m)+1 if law == 'pareto' else rng.standard_t(alpha, m)
        X = np.interp(V, F, x)
        far = V > F[-1]; X[far] = x[-1]+np.log(V[far]/F[-1])/slope
        if law == 'pareto': X[V < F[0]] = x[0]
        else: X[V < F[0]] = x[0]-np.log(V[V < F[0]]/F[0])/slope
        Y = X+rng.standard_normal(m)
        for i, y in enumerate(ys):
            v = V[Y >= y]; s[i] += v.sum(); s2[i] += (v*v).sum(); n[i] += len(v)
    for i, y in enumerate(ys):
        mean = s[i]/n[i]; se = sqrt((s2[i]/n[i]-mean**2)/n[i])
        print('  y=%.1f h=%.4f simulated %.4f +- %.4f' % (y, np.interp(y, ext, hv), mean, se))

def check(delta):
    a = 1+delta; r = a/delta
    lnK = log(r) + log(0.5*exp(-700) + sqrt(2*pi*a/delta)) + 2/(a*delta)+2/a
    c = 0.5*0.5*(1+erf(-1/sqrt(2)))
    bound = log(4/c**2)+delta*(log(2)+lnK)
    print('delta %g: ln rho %.4f, ln bound %.4f, contradiction %s, step 3 ok %s'
          % (delta, log(r), bound, log(r) > bound, log(r) > log(4)+delta*(log(2)+lnK)))
for d in (2e-4, 1e-4, 1e-5, 1e-7, 2.1e-4, 3e-4):
    check(d)
