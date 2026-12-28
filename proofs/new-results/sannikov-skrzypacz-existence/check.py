#!/usr/bin/env python3
"""Floating point check (not a proof) of the two theorems of PROOF.md on the printed equations (15), (16)
of Sannikov and Skrzypacz (7 December 2016).

Method, different from the proof: continuation in the holding costs, starting at equal costs from the closed
form of their Proposition 12 and moving to the target costs by Newton steps. Then the solution is scaled to the
target r and (15), (16) are evaluated at that r.

Run: python3 check.py (needs numpy)
Exit code 0 only if every example passes and every negative control fails."""
import sys
import numpy as np


def matrices_A(b, r, Q, P):
    """A_i from (16): r A + A Q + Q^T A = sym(P^T Q_i) - (b_i/2) E_ii."""
    n = len(b); I = np.eye(n)
    op = r*np.eye(n*n) + np.kron(Q.T, I) + np.kron(I, Q.T)
    out = []
    for i in range(n):
        rhs = (np.outer(P, Q[i]) + np.outer(Q[i], P))/2 - b[i]/2*np.outer(I[i], I[i])
        out.append(np.linalg.solve(op, rhs.ravel()).reshape(n, n))
    return out


def residual15(b, r, Q, P, A):
    """(15): p_i Q_i + q_ii P - 2 (A_i Q^i)^T, one row per trader."""
    return np.array([P[i]*Q[i] + Q[i, i]*P - 2*A[i] @ Q[:, i] for i in range(len(b))])


def chart(b):
    """Coordinates for Q beta = 0, 1^T Q = 0, P beta = -1 (r = 1): N(N-1) numbers."""
    n = len(b); beta = 1/b
    S = np.linalg.svd(np.ones((1, n)))[2][1:].T          # orthonormal basis of sum v = 0
    Pr = np.eye(n) - np.outer(beta, np.ones(n))/beta.sum()
    base = -np.ones(n)/beta.sum()

    def QP(z):
        X = z[:(n-1)**2].reshape(n-1, n-1); y = z[(n-1)**2:]
        return S @ X @ S.T @ Pr, base + y @ S.T @ Pr

    def coords(Q, P):
        return np.r_[(S.T @ Q @ S).ravel(), (P - base) @ S]

    def F(z):
        Q, P = QP(z)
        return (residual15(b, 1.0, Q, P, matrices_A(b, 1.0, Q, P)) @ S).ravel()
    return QP, coords, F


def newton(F, z):
    for _ in range(12):
        v = F(z)
        if np.abs(v).max() < 1e-10*(1 + np.abs(z).max()):
            return z
        h = 1e-6
        J = np.array([(F(z + h*e) - F(z - h*e))/(2*h) for e in np.eye(len(z))]).T
        z = z - np.linalg.solve(J, v)
        if not np.isfinite(z).all() or np.abs(z).max() > 1e6:
            return None
    return None


def solve(b):
    """Solution at r = 1, followed from equal costs."""
    n = len(b); I = np.eye(n)
    Q = (n - 2)/2*(I - 1/n); P = -np.ones(n)/n      # Proposition 12 with b = 1, r = 1
    lam, step = 0.0, 0.2
    while lam < 1:
        new = min(1.0, lam + step)
        bl = b**new
        QP, coords, F = chart(bl)
        start = P*np.exp(np.mean(np.log(b**(new - lam))))     # price scales with costs
        z = newton(F, coords(Q, start))
        ok = z is not None
        if ok:
            Qn, Pn = QP(z)
            ok = (np.diag(Qn) > 0).all() and (Pn < 0).all()
        if ok:
            Q, P, lam, step = Qn, Pn, new, step*1.5
        else:
            step /= 2
            if step < 1e-4:
                raise SystemExit(f"continuation failed for b = {b} at {lam}")
    return Q, P


def conditions(b, r, Q, P):
    """All equations, signs and spectral conditions. Returns (list of failures, facts)."""
    n = len(b); I = np.eye(n); beta = 1/b
    A = matrices_A(b, r, Q, P)
    scale = 1 + max(np.abs(a).max() for a in A)*np.abs(Q).max() + np.abs(P).max()*np.abs(Q).max()
    res15 = np.abs(residual15(b, r, Q, P, A)).max()/scale
    res16 = max(np.abs(r*A[i] + A[i] @ Q + Q.T @ A[i] - (np.outer(P, Q[i]) + np.outer(Q[i], P))/2
                       + b[i]/2*np.outer(I[i], I[i])).max() for i in range(n))/scale
    fail = []
    if res15 > 1e-9: fail.append("(15)")
    if res16 > 1e-9: fail.append("(16)")
    if not (P < 0).all(): fail.append("p_i < 0")
    if not (np.diag(Q) > 0).all(): fail.append("q_ii > 0")
    if np.abs(np.ones(n) @ Q).max() > 1e-8: fail.append("flows sum to zero")
    sv = np.linalg.svd(Q, compute_uv=False)
    if not (np.abs(Q @ beta).max() <= 1e-8*beta.max() and sv[-2] > 1e-8*sv[0] > 0):
        fail.append("ker Q = span(1/b)")
    ev = sorted(np.linalg.eigvals(Q), key=abs)
    re_min = min(e.real for e in ev[1:])
    if not re_min > 1e-10: fail.append("other eigenvalues of Q have Re > 0")
    nt = np.inf
    for i in range(n):
        if Q[i, i] > 0:
            nt = min(nt, np.linalg.eigvals(Q - np.outer(Q[:, i], Q[i])/Q[i, i]).real.min())
    if not nt > -r/2: fail.append("never-trade eigenvalues above -r/2")
    if abs(P @ beta + 1/r) > 1e-8*beta.sum(): fail.append("P beta = -1/r")
    # bound of the proof: 0 <= G_i and sum G_i <= first best, G_i = A_i + b_i E_ii/(2r)  (r = 1 form)
    G = [r*(A[i]) + b[i]/2*np.outer(I[i], I[i]) for i in range(n)]
    first = (np.diag(b) - 1/beta.sum())/2
    low = min(np.linalg.eigvalsh(g).min() for g in G)
    high = np.linalg.eigvalsh(first - sum(G)).min()
    if low < -1e-8*b.max(): fail.append("G_i >= 0")
    if high < -1e-8*b.max(): fail.append("sum G_i <= first best")
    off = Q[~np.eye(n, dtype=bool)].max()
    return fail, dict(res15=res15, res16=res16, maxp=P.max(), minq=np.diag(Q).min(),
                      re=re_min, nt=nt, off=off, G=low, FB=high)


EXAMPLES = [  # label, costs, r, two cost values (then all pairs must trade)
    ("N=3 three costs", [1.0, 4.0, 20.0], 1.0, False),
    ("N=4 four costs", [0.2, 1.0, 3.0, 10.0], 1.0, False),
    ("N=5 one very large trader", [0.02, 1.0, 1.5, 2.0, 3.0], 1.0, False),
    ("N=6 six costs, r=0.05", [0.3, 0.7, 1.0, 2.0, 5.0, 9.0], 0.05, False),
    ("N=7 seven costs, r=2.5", [1.0, 1.3, 1.7, 2.2, 2.9, 4.0, 8.0], 2.5, False),
    ("N=8 eight costs", [0.1, 0.25, 0.6, 1.0, 1.8, 3.0, 7.0, 15.0], 1.0, False),
    ("N=6 two costs 2+4, r=0.3", [30.0, 30.0, 1.0, 1.0, 1.0, 1.0], 0.3, True),
    ("N=5 two costs 1+4", [0.05, 1.0, 1.0, 1.0, 1.0], 1.0, True),
]


def main():
    bad = 0; keep = None
    for label, b, r, two in EXAMPLES:
        b = np.array(b)
        Q1, P1 = solve(b)
        Q, P = r*Q1, P1/r                       # (P,Q,A) -> (P/r, rQ, A/r)
        fail, f = conditions(b, r, Q, P)
        if two and not f["off"] < 0: fail.append("all pairs trade")
        bad += bool(fail); keep = keep or (b, r, Q, P)
        print(f"{'ok  ' if not fail else 'FAIL'} {label}: res {f['res15']:.0e}/{f['res16']:.0e}, max p {f['maxp']:.2e}, "
              f"min q {f['minq']:.2e}, min Re {f['re']:.2e}, never-trade {f['nt']:.2e}, max off-diagonal {f['off']:.2e}"
              + (f"  failed: {fail}" if fail else ""))
    b, r, Q, P = keep; n = len(b)
    controls = [
        ("price coefficient of trader 1 changed by 1 percent", Q, P*np.r_[1.01, np.ones(n-1)]),
        ("no-trade solution Q = 0 (solves (15), (16), not an equilibrium of the theorem)", 0*Q, P),
        ("sign of Q reversed", -Q, P),
        ("solution for r = 1 used at r = 2", Q, P),
    ]
    for k, (label, Qc, Pc) in enumerate(controls):
        fail, _ = conditions(b, 2.0 if k == 3 else r, Qc, Pc)
        bad += not fail
        print(f"{'ok  ' if fail else 'FAIL'} control, {label}: rejected by {fail}")
    print("ALL PASSED" if not bad else f"{bad} PROBLEMS")
    sys.exit(bool(bad))


main()
