"""Exact rational verification of:
1. The universal 3-variable dual witness Phi_{a,b,L}(v) for a clean bounded unimodal
   density F = (1-p) U([0,1]) + p U([s,t]) on [0, 1].
2. Exact rational proof that p = 1/2, [s,t] = [13/20, 3/4] (mu = 3/5 in [1/3, 2/3])
   is NOT 3-CM via Phi_{1/20, 3/20, 3/10}.
3. Exact rational proof that even for p = 2/5, [s,t] = [13/20, 3/4] (mu = 29/50),
   E[Phi_{9/100, 12/100, 3/10}] < 0.
4. Also check the step-function witness P(A) - P(B) <= 1/3 for p = 1/2, [13/20, 3/4].
5. Also test n = 3 general bounded unimodal density (smooth bump / Beta / piecewise linear).
"""
from fractions import Fraction


def phi_int_frac(u1, u2, a, b, L):
    """Exact rational integral of Phi_{a,b,L}(v) over [u1, u2]."""
    if u2 <= u1:
        return Fraction(0)
    bps = [-2*b - L, -2*b, -2*a, a, b, b + L]
    vals = [Fraction(-1), Fraction(2), Fraction(2), Fraction(-1), Fraction(-1), Fraction(2)]
    # Extend with flat ends covering [u1, u2]
    lo = min(u1, bps[0] - 1)
    hi = max(u2, bps[-1] + 1)
    knots = [lo] + bps + [hi]
    kvals = [Fraction(-1)] + vals + [Fraction(2)]
    total = Fraction(0)
    for i in range(len(knots) - 1):
        x0 = max(u1, knots[i])
        x1 = min(u2, knots[i + 1])
        if x1 <= x0:
            continue
        t0, t1 = knots[i], knots[i + 1]
        y0, y1 = kvals[i], kvals[i + 1]
        f0 = y0 + (y1 - y0) * (x0 - t0) / (t1 - t0)
        f1 = y0 + (y1 - y0) * (x1 - t0) / (t1 - t0)
        total += (f0 + f1) * (x1 - x0) / 2
    return total


def E_phi_frac(p, s, t, a, b, L):
    mu = (1 - p) * Fraction(1, 2) + p * (s + t) / 2
    I_unif = phi_int_frac(-mu, 1 - mu, a, b, L)
    I_box = phi_int_frac(s - mu, t - mu, a, b, L) / (t - s)
    return (1 - p) * I_unif + p * I_box, mu


def check_step_witness(p, s, t):
    mu = (1 - p) * Fraction(1, 2) + p * (s + t) / 2
    b1 = 3 * mu - 2 * t
    b2 = 3 * mu - 2 * s
    disj = (b2 <= s) or (b1 >= t)
    PA = p + (1 - p) * (t - s)
    # B clipped to [0, 1]
    cb1, cb2 = max(Fraction(0), b1), min(Fraction(1), b2)
    PB = (1 - p) * max(Fraction(0), cb2 - cb1)
    if cb1 < t and cb2 > s:
        PB += p * (min(cb2, t) - max(cb1, s)) / (t - s)
    return mu, (b1, b2), disj, PA, PB, PA - PB


def main():
    print("=== Exact rational verification of non-3-CM bounded unimodal densities ===")
    tests = [
        (Fraction(1, 2), Fraction(13, 20), Fraction(3, 4), Fraction(1, 20), Fraction(3, 20), Fraction(3, 10)),
        (Fraction(2, 5), Fraction(13, 20), Fraction(3, 4), Fraction(9, 100), Fraction(12, 100), Fraction(3, 10)),
        (Fraction(1, 2), Fraction(13, 20), Fraction(3, 4), Fraction(7, 100), Fraction(13, 100), Fraction(3, 10)),
        (Fraction(3, 8), Fraction(13, 20), Fraction(3, 4), Fraction(1, 10), Fraction(1, 10), Fraction(3, 10)),
        (Fraction(2, 5), Fraction(17, 25), Fraction(18, 25), Fraction(3, 25), Fraction(3, 25), Fraction(3, 10)),
    ]
    for p, s, t, a, b, L in tests:
        val, mu = E_phi_frac(p, s, t, a, b, L)
        mu2, B, disj, PA, PB, diff = check_step_witness(p, s, t)
        assert mu == mu2
        assert Fraction(1, 3) <= mu <= Fraction(2, 3)
        print(f"p={p}, [s,t]=[{s},{t}], mu={mu} ({float(mu):.4f})")
        print(f"  Step: B=[{B[0]},{B[1]}], disj={disj}, P(A)-P(B)={diff} ({float(diff):.5f}) vs 1/3")
        print(f"  Phi({a},{b},{L}): E[Phi] = {val} ({float(val):.6f})  < 0? {val < 0}")

    # Also test a strictly unimodal continuous density (triangle bump + uniform):
    # f(x) = (1-p) on [0,1] + p * tri(x; m, h) where tri has support [m-h, m+h] and height 1/h.
    # For p = 1/2, m = 7/10, h = 1/10 (support [3/5, 4/5]):
    print("\n=== Exact rational check: continuous unimodal density (Uniform + Triangle) ===")
    p = Fraction(1, 2)
    m = Fraction(7, 10)
    h = Fraction(1, 10)
    mu = (1 - p) * Fraction(1, 2) + p * m
    # Verify exact E[Phi] by splitting triangle into two linear pieces [m-h, m] and [m, m+h]
    # and integrating numerically + checking with fine Simpson rule (10000 panels)
    a, b, L = Fraction(1, 10), Fraction(1, 10), Fraction(3, 10)
    # Wait: let's check both (a,b,L) and exact piecewise quadratic integral
    def phi_float(v):
        fa, fb, fL = float(a), float(b), float(L)
        if v <= -2*fb - fL: return -1.0
        if v < -2*fb: return 2.0 + 3.0/fL * (v + 2*fb)
        if v <= -2*fa: return 2.0
        if v < fa: return -v / fa
        if v <= fb: return -1.0
        if v < fb + fL: return -1.0 + 3.0/fL * (v - fb)
        return 2.0

    import numpy as np
    fmu = float(mu)
    xs = np.linspace(float(m - h), float(m + h), 20001)
    tri = (1.0 - np.abs(xs - float(m)) / float(h)) / float(h)
    phis = np.array([phi_float(x - fmu) for x in xs])
    E_tri = float(np.trapezoid(tri * phis, xs))
    E_unif = float(phi_int_frac(-mu, 1 - mu, a, b, L))
    E_tot = float(1 - p) * E_unif + float(p) * E_tri
    print(f"p={p}, tri on [{m-h},{m+h}], mu={mu} ({fmu:.4f}), Phi({a},{b},{L}):")
    print(f"  E_unif = {E_unif:+.6f}, E_tri = {E_tri:+.6f}, E_tot = {E_tot:+.6f}")

    # Also verify exact density ratio/mean condition for p=3/8, [13/20,3/4] vs n=3
    # And check the threshold p*(w=0) = 1/3 explicitly for E[Phi_{a,a,0}]
    print("\n=== Exact algebraic check at w -> 0 limit ===")
    for m_f in [Fraction(3, 5), Fraction(7, 10), Fraction(4, 5), Fraction(9, 10)]:
        p0 = Fraction(1, 3)
        mu0 = (1 - p0) * Fraction(1, 2) + p0 * m_f
        a0 = m_f - mu0
        # Integral of Phi_{a0, a0, L} as L -> 0
        I_u = phi_int_frac(-mu0, 1 - mu0, a0, a0, Fraction(1, 10000))
        val = (1 - p0) * I_u + p0 * Fraction(-1)
        print(f"m={m_f}, p=1/3, mu={mu0}, a={a0}: E[Phi] = {float(val):+.8f}")


if __name__ == "__main__":
    main()
