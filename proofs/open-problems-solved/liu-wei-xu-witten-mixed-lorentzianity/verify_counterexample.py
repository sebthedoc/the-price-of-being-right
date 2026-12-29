"""Standalone exact verification of a counterexample to Conjecture 1.1 of
Liu, Wei, and Xu (arXiv:2612.38730v1, 23 Dec 2026).

Counterexample:
  g = 0, r = 6, n = 7, a = (2, 2, 2, 2, 2, 2, 4), c = 2, d = 2, l = 0, s >= 595.

For every s >= 595, the homogeneous quadratic polynomial
  F_{0, a; s, 0}^{(6)}(x_1, ..., x_7, y_1, ..., y_s)
has a Hessian H_s with at least two positive eigenvalues, so it is neither
Lorentzian nor identically zero.

A second counterexample is also verified:
  g = 0, r = 6, n = 8, a = (1, 3, 3, 3, 3, 3, 3, 3), c = 3, d = 2, l = 0, s >= 714.

Usage: python3 verify_counterexample.py
"""

from fractions import Fraction
from functools import lru_cache
from math import factorial


def primary_g0(r, a):
    """Exact genus-0 primary Witten r-spin number C(a) via PPZ Theorem 2:
    C(a) = ((n-3)! / r^{n-3}) * dim((otimes_i Sym^{b_i} C^2)^{SL_2}),
    where b_i = r - 2 - a_i and sum b_i = 2k with k = r + 1 - n.
    Computed via the SL_2 character weight count.
    """
    n = len(a)
    if n < 3:
        return Fraction(0)
    M = r - 2
    if any(x < 0 or x > M for x in a):
        return Fraction(0)
    num_c = sum(a) - M
    if num_c < 0 or num_c % r != 0:
        return Fraction(0)
    c = num_c // r
    if n - 3 != c:
        return Fraction(0)
    k = r + 1 - n
    if k < 0:
        return Fraction(0)
    poly = {0: 1}
    for x in a:
        b = M - x
        if b == 0:
            continue
        npoly = {}
        for deg, coeff in poly.items():
            for j in range(-b, b + 1, 2):
                npoly[deg + j] = npoly.get(deg + j, 0) + coeff
        poly = npoly
    inv = poly.get(0, 0) - poly.get(2, 0)
    return Fraction(inv * factorial(n - 3), r ** (n - 3))


@lru_cache(maxsize=None)
def desc_g0_sorted(r, state):
    """Exact genus-0 descendant Witten r-spin number via genus-0 TRR."""
    n = len(state)
    if n < 3:
        return Fraction(0)
    M = r - 2
    sum_a = 0
    sum_e = 0
    for e, a in state:
        if e < 0 or a < 0 or a > M:
            return Fraction(0)
        sum_a += a
        sum_e += e
    num_c = sum_a - M
    if num_c < 0 or num_c % r != 0:
        return Fraction(0)
    c = num_c // r
    d = n - 3 - c
    if d != sum_e:
        return Fraction(0)
    if d == 0:
        return primary_g0(r, tuple(a for _, a in state))

    idx1 = next(i for i, (e, _) in enumerate(state) if e > 0)
    e1, a1 = state[idx1]
    others = [i for i in range(n) if i != idx1]
    p2, p3 = state[others[0]], state[others[1]]
    rest = [state[i] for i in others[2:]]
    m = len(rest)

    total = Fraction(0)
    for mask in range(1 << m):
        J = [rest[bit] for bit in range(m) if (mask >> bit) & 1]
        K = [rest[bit] for bit in range(m) if not ((mask >> bit) & 1)]
        b = (M - a1 - sum(a for _, a in J)) % r
        if b > M:
            continue
        vJ = desc_g0_sorted(r, tuple(sorted([(e1 - 1, a1), (0, b)] + J)))
        if vJ == 0:
            continue
        vK = desc_g0_sorted(r, tuple(sorted([(0, M - b), p2, p3] + K)))
        if vK != 0:
            total += vJ * vK
    return total


def desc_g0(r, pairs):
    return desc_g0_sorted(r, tuple(sorted(pairs)))


def trr_all_choices(r, pairs):
    """Verify TRR gives the same value for every choice of (i1, i2, i3)."""
    M = r - 2
    n = len(pairs)
    vals = set()
    for i1 in range(n):
        if pairs[i1][0] == 0:
            continue
        e1, a1 = pairs[i1]
        for i2 in range(n):
            if i2 == i1:
                continue
            for i3 in range(i2 + 1, n):
                if i3 == i1:
                    continue
                p2, p3 = pairs[i2], pairs[i3]
                rest = [pairs[i] for i in range(n) if i not in (i1, i2, i3)]
                m = len(rest)
                total = Fraction(0)
                for mask in range(1 << m):
                    J = [rest[bit] for bit in range(m) if (mask >> bit) & 1]
                    K = [rest[bit] for bit in range(m) if not ((mask >> bit) & 1)]
                    b = (M - a1 - sum(a for _, a in J)) % r
                    if b > M:
                        continue
                    vJ = desc_g0(r, [(e1 - 1, a1), (0, b)] + J)
                    if vJ == 0:
                        continue
                    vK = desc_g0(r, [(0, M - b), p2, p3] + K)
                    total += vJ * vK
                vals.add(total)
    assert len(vals) == 1, f"Inconsistent TRR for {pairs}: {vals}"
    return next(iter(vals))


def kappa1_boundary(r, pairs):
    """Compute <W prod tau_{e_i, a_i} kappa_1>_0 using the boundary formula
    kappa_1 = sum_{S|Sc} ((|S|-1)(|Sc|-1)/(n-1)) delta_S.
    """
    n = len(pairs)
    M = r - 2
    total = Fraction(0)
    for mask in range(1 << (n - 1)):
        S = [pairs[0]]
        Sc = []
        for bit in range(n - 1):
            if (mask >> bit) & 1:
                S.append(pairs[bit + 1])
            else:
                Sc.append(pairs[bit + 1])
        if len(S) < 2 or len(Sc) < 2:
            continue
        b = (M - sum(a for _, a in S)) % r
        if b > M:
            continue
        w = Fraction((len(S) - 1) * (len(Sc) - 1), n - 1)
        total += w * desc_g0(r, S + [(0, b)]) * desc_g0(r, Sc + [(0, M - b)])
    return total


def kappa1_sq_boundary(r, a):
    """Compute <W kappa_1^2>_0 by intersecting the boundary formula for kappa_1
    with kappa_1 (which restricts to kappa_1^{(S)} + kappa_1^{(Sc)}).
    """
    n = len(a)
    M = r - 2
    pairs = [(0, x) for x in a]
    total = Fraction(0)
    for mask in range(1 << (n - 1)):
        S = [pairs[0]]
        Sc = []
        for bit in range(n - 1):
            if (mask >> bit) & 1:
                S.append(pairs[bit + 1])
            else:
                Sc.append(pairs[bit + 1])
        if len(S) < 2 or len(Sc) < 2:
            continue
        b = (M - sum(x for _, x in S)) % r
        if b > M:
            continue
        w = Fraction((len(S) - 1) * (len(Sc) - 1), n - 1)
        s1 = kappa1_boundary(r, S + [(0, b)])
        c2 = desc_g0(r, Sc + [(0, M - b)])
        c1 = desc_g0(r, S + [(0, b)])
        s2 = kappa1_boundary(r, Sc + [(0, M - b)])
        total += w * (s1 * c2 + c1 * s2)
    return total


def det3(G):
    return (
        G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1])
        - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
        + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0])
    )


def verify_counterexample_1():
    r = 6
    a = (2, 2, 2, 2, 2, 2, 4)
    base = [(0, x) for x in a]

    h_22 = trr_all_choices(r, [(2, 2)] + [(0, 2)] * 5 + [(0, 4)])
    h_22p = trr_all_choices(r, [(1, 2), (1, 2)] + [(0, 2)] * 4 + [(0, 4)])
    h_24 = trr_all_choices(r, [(1, 2), (1, 4)] + [(0, 2)] * 5)
    h_44 = trr_all_choices(r, [(2, 4)] + [(0, 2)] * 6)
    h_2k = trr_all_choices(r, [(2, 0), (1, 2)] + [(0, 2)] * 5 + [(0, 4)])
    h_4k = trr_all_choices(r, [(2, 0), (1, 4)] + [(0, 2)] * 6)
    t_k1k1 = trr_all_choices(r, [(2, 0), (2, 0)] + base)
    h_k2 = trr_all_choices(r, [(3, 0)] + base)
    h_kk = t_k1k1 - h_k2

    assert h_2k == kappa1_boundary(r, [(1, 2)] + [(0, 2)] * 5 + [(0, 4)])
    assert h_4k == kappa1_boundary(r, [(1, 4)] + [(0, 2)] * 6)
    assert h_kk == kappa1_sq_boundary(r, a)

    # Check exact values
    assert h_22 == Fraction(1, 3)
    assert h_22p == Fraction(5, 6)
    assert h_24 == Fraction(1, 2)
    assert h_44 == Fraction(7, 36)
    assert h_2k == Fraction(20, 9)
    assert h_4k == Fraction(25, 18)
    assert h_kk == Fraction(235, 36)
    assert h_k2 == Fraction(25, 36)

    # In eq. (1.1), each unused kappa-variable contributes kappa_0 = 2g - 2 + n.
    # For g = 0, n = 7, kappa_0 = 5. Dividing H_s by kappa_0^{s-2} and choosing
    # v_1 = (1/kappa_0)(1^6, 0; 0^s), v_2 = (1/kappa_0)(0^6, 1; 0^s), v_3 = (0^7; (1/s)^s)
    # yields the 3 x 3 Gram matrix G_s below (with diagonal y_u,y_u entry kappa_0 * h_k2).
    kappa0 = len(a) - 2
    assert kappa0 == 5

    def G_of(s_val):
        x = h_kk - (h_kk - kappa0 * h_k2) / s_val
        return [
            [6 * (h_22 + 5 * h_22p), 6 * h_24, 6 * h_2k],
            [6 * h_24, h_44, h_4k],
            [6 * h_2k, h_4k, x],
        ]

    for s_val in (1, 10, 100, 594, 595, 1135, 2000):
        G = G_of(s_val)
        d = det3(G)
        assert d == Fraction(25 * (594 - s_val), 1296 * s_val)

    # Explicit orthogonal pair with positive quadratic form at s = 595
    G = G_of(595)
    S11 = G[1][1] - G[0][1] ** 2 / G[0][0]
    S12 = G[1][2] - G[0][1] * G[0][2] / G[0][0]
    S22 = G[2][2] - G[0][2] ** 2 / G[0][0]
    w2 = Fraction(1)
    w3 = -S12 / S22
    w1 = -(G[0][1] * w2 + G[0][2] * w3) / G[0][0]
    e0 = [Fraction(1), Fraction(0), Fraction(0)]
    w = [w1, w2, w3]
    q00 = sum(e0[i] * G[i][j] * e0[j] for i in range(3) for j in range(3))
    q0w = sum(e0[i] * G[i][j] * w[j] for i in range(3) for j in range(3))
    qww = sum(w[i] * G[i][j] * w[j] for i in range(3) for j in range(3))
    assert q00 == Fraction(27)
    assert q0w == Fraction(0)
    assert qww > 0

    print("Counterexample 1 PASSED: r=6, g=0, n=7, a=(2,2,2,2,2,2,4), l=0, kappa_0=5, s>=595")
    print(f"  det(G_594) = {det3(G_of(594))}, det(G_595) = {det3(G)}")
    print(f"  Certificate at s=595: w=({w1}, {w2}, {w3})")
    print(f"    q(e0,e0)={q00}, q(e0,w)={q0w}, q(w,w)={qww} > 0")


def verify_counterexample_2():
    r = 6
    a = (1, 3, 3, 3, 3, 3, 3, 3)
    base = [(0, x) for x in a]

    h_11 = desc_g0(r, [(2, 1)] + [(0, 3)] * 7)
    h_13 = desc_g0(r, [(1, 1), (1, 3)] + [(0, 3)] * 6)
    h_33 = desc_g0(r, [(0, 1), (2, 3)] + [(0, 3)] * 6)
    h_33p = desc_g0(r, [(0, 1), (1, 3), (1, 3)] + [(0, 3)] * 5)
    h_1k = desc_g0(r, [(2, 0), (1, 1)] + [(0, 3)] * 7)
    h_3k = desc_g0(r, [(2, 0), (0, 1), (1, 3)] + [(0, 3)] * 6)
    h_k2 = desc_g0(r, [(3, 0)] + base)
    h_kk = desc_g0(r, [(2, 0), (2, 0)] + base) - h_k2

    assert h_1k == kappa1_boundary(r, [(1, 1)] + [(0, 3)] * 7)
    assert h_3k == kappa1_boundary(r, [(0, 1), (1, 3)] + [(0, 3)] * 6)
    assert h_kk == kappa1_sq_boundary(r, a)

    kappa0 = len(a) - 2
    assert kappa0 == 6

    def G_of(s_val):
        x = h_kk - (h_kk - kappa0 * h_k2) / s_val
        return [
            [7 * (h_33 + 6 * h_33p), 7 * h_13, 7 * h_3k],
            [7 * h_13, h_11, h_1k],
            [7 * h_3k, h_1k, x],
        ]

    d_713 = det3(G_of(713))
    d_714 = det3(G_of(714))
    assert d_713 > 0
    assert d_714 < 0
    assert G_of(714)[0][0] > 0
    m01 = G_of(714)[0][0] * G_of(714)[1][1] - G_of(714)[0][1] ** 2
    assert m01 < 0

    G_inf = [
        [7 * (h_33 + 6 * h_33p), 7 * h_13, 7 * h_3k],
        [7 * h_13, h_11, h_1k],
        [7 * h_3k, h_1k, h_kk],
    ]
    s_crit = m01 * (h_kk - kappa0 * h_k2) / det3(G_inf)
    assert s_crit == Fraction(102009, 143)

    print("Counterexample 2 PASSED: r=6, g=0, n=8, a=(1,3,3,3,3,3,3,3), l=0, kappa_0=6, s>=714")
    print(f"  s_crit = {s_crit} ({float(s_crit):.6f})")
    print(f"  det(G_713) = {d_713} > 0, det(G_714) = {d_714} < 0, minor(0,1) = {m01} < 0")


if __name__ == "__main__":
    verify_counterexample_1()
    verify_counterexample_2()
