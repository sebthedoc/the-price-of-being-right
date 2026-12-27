"""Numerical sanity check of the deterministic facts used in RESULT.md (not part of the proof)."""
import numpy as np
from scipy.linalg import expm
rng = np.random.default_rng(1)
def field(h, n, alpha, sig, lam, gam):
    """Matrix A_h with u(0) = -A_h x for the deterministic equilibrium on horizon h (b = 0)."""
    M = lam*(np.eye(n)+np.ones((n, n))); C = gam*(np.ones((n, n))-np.eye(n))
    K = np.block([[np.zeros((n, n)), np.eye(n)],
                  [np.linalg.solve(M, sig**2*np.diag(alpha)), -np.linalg.solve(M, C)]])
    E = expm(K*h)
    return np.linalg.solve(E[:n, n:], E[:n, :n])
worst = 0.0
for _ in range(20):
    n = int(rng.integers(2, 5)); alpha = rng.uniform(0, 5, n)
    sig, lam, gam = rng.uniform(.2, 2), rng.uniform(.2, 2), rng.uniform(0, 3)
    dev = [np.linalg.norm(field(h, n, alpha, sig, lam, gam)-np.eye(n)/h) for h in (1, .3, .1, .03, .01, .003)]
    worst = max(worst, max(dev))
    assert dev[-1] < 2*dev[-2]+1     # A(t) - I/(T-t) stays bounded
print("max |A_h - I/h| over 20 random cases:", round(worst, 3))
# identity: d/ds[lam X_i X/(T-s)] + lam u_i U = lam (u_i + X_i/(T-s)) (U + X/(T-s))
for _ in range(1000):
    xi, x, ui, u, r = rng.normal(size=5); r = abs(r)+.1
    lhs = (ui*x+xi*u)/r + xi*x/r**2 + ui*u
    assert abs(lhs-(ui+xi/r)*(u+x/r)) < 1e-8*(1+abs(lhs))
print("identity ok")
