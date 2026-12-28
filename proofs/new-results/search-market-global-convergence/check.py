"""Checks for b67: (1) exact data for the dominance counterexample, (2) Phi falls
along solutions and solutions reach the steady state, for R = lam*x*y + rho*min(x,y)."""
from fractions import Fraction as F
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq

# (1) K=3, a=10, b=1, lam=1, c=1: steady state chosen first, then m and d.
a, b, lam, c = F(10), F(1), F(1), F(1)
x, y = F(1, 100), F(1, 10)
z = x * (b + lam * y) / a
A = z + 3 * x
m = (1 - A) / 3
d = y * (c + lam * x) / (m - y)
assert a*z - b*x - lam*x*y == 0 and d*m - (c+d)*y - lam*x*y == 0 and 0 < y < m and d > 0
# at the smallest weight w the x-row needs w*(lam*y+a+b) > 2*a*w
assert lam*y + a + b < 2*a
print("counterexample: A", A, "m", m, "d", d, "diag", lam*y+a+b, "< off", 2*a)

# (2) random extreme parameters
rng = np.random.default_rng(1)
worst_up, worst_eq, n = 0.0, 0.0, 0
for trial in range(60):
    K = int(rng.integers(1, 6))
    u = lambda lo, hi: 10 ** rng.uniform(lo, hi, K)
    a, b, gam, lam = u(-1, 2), u(-1, 1), u(-1, 1), u(-1, 3)
    rho = u(-1, 2) if trial % 2 else np.zeros(K)
    w = rng.dirichlet(np.ones(K + 1)); A, mm = w[0], w[1:]
    D = gam * mm * rng.uniform(0.05, 0.95, K)          # D = d*m with d < gamma
    R = lambda i, s, t: lam[i]*s*t + rho[i]*min(s, t)

    def f(_, u_):
        X, Y = u_[:K], u_[K:]
        r = np.array([R(i, X[i], Y[i]) for i in range(K)])
        return np.concatenate([a*(A - X.sum()) - b*X - r, D - gam*Y - r])

    def H(i, X, Y):
        g = lambda s: (lam[i]*s + rho[i]*(s > Y)) / (b[i]*s + R(i, s, Y))
        cut = [0, min(Y, X), X]
        return sum(quad(g, cut[k] + 1e-300, cut[k+1], limit=200)[0] for k in range(2) if cut[k+1] > cut[k])

    def xstar(i, Y):
        rest = D[i] - gam[i]*Y
        if rest <= 0: return 0.0
        if R(i, A, Y) <= rest: return A
        return brentq(lambda s: R(i, s, Y) - rest, 0, A, xtol=1e-15)

    start = np.concatenate([rng.dirichlet(np.ones(K+1))[:K]*A, mm*rng.uniform(0.01, 1, K)])
    sol = solve_ivp(f, (0, 200), start, method="LSODA", rtol=1e-10, atol=1e-13, dense_output=True)
    worst_eq = max(worst_eq, np.abs(f(0, sol.y[:, -1])).max())
    # dPhi/dt from the gradient formula, and Phi differences from path integration
    for t in np.concatenate([np.linspace(1e-3, 0.2, 12), np.linspace(0.3, 20, 12)]):
        s = sol.sol(t); X, Y = s[:K], s[K:]; v = f(0, s); zz = A - X.sum()
        der = 0.0
        for i in range(K):
            r = R(i, X[i], Y[i])
            der += v[i]*np.log((b[i]*X[i] + r)/(a[i]*zz)) + v[K+i]*(H(i, X[i], Y[i]) - H(i, xstar(i, Y[i]), Y[i]))
        worst_up = max(worst_up, der); n += 1
print("points", n, "largest dPhi/dt", worst_up, "largest |velocity| at t=200", worst_eq)

# (3) independent check for R = lam*x*y: Phi in closed form, evaluated along solutions.
worst = -np.inf
for trial in range(300):
    K = int(rng.integers(1, 8))
    u = lambda lo, hi: 10 ** rng.uniform(lo, hi, K)
    a, b, gam, lam = u(-1, 2), u(-1, 1), u(-1, 1), u(-1, 3)
    w = rng.dirichlet(np.ones(K + 1)); A, mm = w[0], w[1:]
    D = gam * mm * rng.uniform(0.05, 0.95, K)
    def f(_, u_):
        X, Y = u_[:K], u_[K:]
        return np.concatenate([a*(A - X.sum()) - b*X - lam*X*Y, D - gam*Y - lam*X*Y])
    def Phi(u_):
        X, Y = u_[:K], u_[K:]; z = A - X.sum()
        return z*np.log(z) - z + np.sum(X*np.log(X*(b+lam*Y)/a) - X - (D/b)*np.log(Y) + (D/b + gam/lam)*np.log(b+lam*Y))
    start = np.concatenate([rng.dirichlet(np.ones(K+1))[:K]*A, mm*rng.uniform(0.01, 1, K)])
    sol = solve_ivp(f, (0, 100), start, method="LSODA", rtol=1e-10, atol=1e-13, t_eval=np.geomspace(1e-3, 100, 60))
    v = np.array([Phi(sol.y[:, j]) for j in range(sol.y.shape[1])])
    worst = max(worst, np.max(np.diff(v) / (1 + np.abs(v[1:]))))
print("closed form: largest relative increase of Phi over 300 markets", worst)
