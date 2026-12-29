#!/usr/bin/env python3
"""Rigorous interval-arithmetic verification (mpmath.iv) of rational counterexamples
to Chares's conjecture on the 3D p-norm cone P_{p,2}.

Uses a 2nd-order interval jet (f, f', f'') to apply the exact midpoint quadrature
error bound:
    int_a^b f(u) du in (b - a) * f(m) + ((b - a)^3 / 24) * f''([a, b])
on a graded/uniform partition of [0, 1 - tail_delta], plus a rigorous closed-form
bound on [1 - tail_delta, 1].

Certifies:
  1. p = 3/2 (q = 3),   kappa = 3/4, w = (5, 4, 0),  h = (1, 1, 0):  R_p(w, h) > 3/4.
  2. p = 3   (q = 3/2), kappa = 3/4, w = (10, 9, 0), h = (-1, 1, 0): R_p(w, h) > 3/4.
  3. p = 4   (q = 4/3), kappa = 4/5, w = (10, 9, 0), h = (-1, 1, 0): R_p(w, h) > 4/5.
"""
import mpmath as mp
from mpmath import iv

mp.mp.dps = 50
iv.dps = 50


def jet_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def jet_mul(x, y):
    return (
        x[0] * y[0],
        x[1] * y[0] + x[0] * y[1],
        x[2] * y[0] + 2 * x[1] * y[1] + x[0] * y[2],
    )


def jet_pow(x, alpha):
    # (x^alpha)' = alpha x^{alpha-1} x'
    # (x^alpha)'' = alpha (alpha-1) x^{alpha-2} (x')^2 + alpha x^{alpha-1} x''
    v = x[0] ** alpha
    v1 = alpha * (x[0] ** (alpha - 1)) * x[1]
    v2 = (
        alpha * (alpha - 1) * (x[0] ** (alpha - 2)) * (x[1] ** 2)
        + alpha * (x[0] ** (alpha - 1)) * x[2]
    )
    return (v, v1, v2)


def make_integrand_jets(u, q, inv_q, t_iv, x1_iv, h0_iv, h1_iv):
    """Return 2nd-order jets of g_k(u) for k = 0, 1, 2, 3 where
        g_k(u) = (1 - u^q)^{1/q} [ (h0 + h1 u)^k (t + x1 u)^{-3-k}
                                  + (h0 - h1 u)^k (t - x1 u)^{-3-k} ].
    """
    # Jet of 1 - u^q: valid for u > 0 (we handle [0, eps] separately if q < 2)
    uj = (u, iv.mpf(1), iv.mpf(0))
    one_minus_uq = jet_add((iv.mpf(1), iv.mpf(0), iv.mpf(0)), jet_mul((-iv.mpf(1), iv.mpf(0), iv.mpf(0)), jet_pow(uj, q)))
    wj = jet_pow(one_minus_uq, inv_q)

    Ap = (t_iv + x1_iv * u, x1_iv, iv.mpf(0))
    Am = (t_iv - x1_iv * u, -x1_iv, iv.mpf(0))
    Bp = (h0_iv + h1_iv * u, h1_iv, iv.mpf(0))
    Bm = (h0_iv - h1_iv * u, -h1_iv, iv.mpf(0))

    jets = []
    for k in range(4):
        tp = jet_pow(Ap, iv.mpf(-3 - k))
        tm = jet_pow(Am, iv.mpf(-3 - k))
        if k > 0:
            tp = jet_mul(jet_pow(Bp, iv.mpf(k)), tp)
            tm = jet_mul(jet_pow(Bm, iv.mpf(k)), tm)
        jets.append(jet_mul(wj, jet_add(tp, tm)))
    return jets


def certify_axis_ratio(p_num, p_den, t, x1, h0, h1, n_left=400, n_right=200, eps0=1e-6, eps1=1e-6):
    """Return certified interval enclosure for R_p((t, x1, 0), (h0, h1, 0)).

    Splits [0, 1] into:
      - [0, eps0]: trivial direct interval enclosure (avoids u^{q-2} singularity when q < 2)
      - [eps0, 1 - eps1]: midpoint rule with exact 2nd-derivative interval error bound
      - [1 - eps1, 1]: trivial direct interval enclosure using 1 - u^q <= q * (1 - u)
    """
    p = iv.mpf(p_num) / iv.mpf(p_den)
    q = p / (p - 1)
    inv_q = iv.mpf(1) / q
    t_iv = iv.mpf(t)
    x1_iv = iv.mpf(x1)
    h0_iv = iv.mpf(h0)
    h1_iv = iv.mpf(h1)

    coeffs = [iv.mpf(1), iv.mpf(-3), iv.mpf(12), iv.mpf(-60)]
    totals = [iv.mpf(0) for _ in range(4)]

    # Build graded partition on [eps0, 1 - eps1]: geometric near 0 and 1, uniform in middle
    e0 = iv.mpf(str(eps0))
    e1 = iv.mpf(str(eps1))
    pts = []
    # Geometric from eps0 up to 0.05
    cur = e0
    while cur.b < 0.05:
        pts.append(cur)
        cur = cur * iv.mpf(1.25)
    # Uniform from 0.05 to 0.95
    n_mid = n_left
    a_mid = iv.mpf('0.05')
    b_mid = iv.mpf('0.95')
    for i in range(n_mid):
        pts.append(a_mid + (b_mid - a_mid) * iv.mpf(i) / iv.mpf(n_mid))
    # Geometric from 0.95 to 1 - eps1
    pts_r = []
    cur = e1
    while cur.b < 0.05:
        pts_r.append(iv.mpf(1) - cur)
        cur = cur * iv.mpf(1.25)
    pts.extend(reversed(pts_r))

    # Integrate on [eps0, 1 - eps1] using exact midpoint rule with 2nd-derivative enclosure
    inv24 = iv.mpf(1) / iv.mpf(24)
    for i in range(len(pts) - 1):
        a = pts[i]
        b = pts[i + 1]
        h = b - a
        mid = (a + b) / iv.mpf(2)
        u_box = iv.mpf([a.a, b.b])

        mid_jets = make_integrand_jets(mid, q, inv_q, t_iv, x1_iv, h0_iv, h1_iv)
        box_jets = make_integrand_jets(u_box, q, inv_q, t_iv, x1_iv, h0_iv, h1_iv)
        h3_24 = (h ** 3) * inv24
        for k in range(4):
            totals[k] += h * mid_jets[k][0] + h3_24 * box_jets[k][2]

    # Left tail [0, eps0]: weight in [(1 - eps0^q)^{1/q}, 1]
    u_left = iv.mpf([0, e0.b])
    w_left = (iv.mpf(1) - u_left ** q) ** inv_q
    Ap = t_iv + x1_iv * u_left
    Am = t_iv - x1_iv * u_left
    Bp = h0_iv + h1_iv * u_left
    Bm = h0_iv - h1_iv * u_left
    for k in range(4):
        tk = w_left * ((Bp ** k) * (Ap ** (-3 - k)) + (Bm ** k) * (Am ** (-3 - k)))
        totals[k] += e0 * tk

    # Right tail [1 - eps1, 1]: for q > 1, 0 <= 1 - u^q <= q * (1 - u) <= q * eps1
    u_right = iv.mpf([(iv.mpf(1) - e1).a, iv.mpf(1).b])
    w_right = iv.mpf([0, ((q * e1) ** inv_q).b])
    Ap = t_iv + x1_iv * u_right
    Am = t_iv - x1_iv * u_right
    Bp = h0_iv + h1_iv * u_right
    Bm = h0_iv - h1_iv * u_right
    for k in range(4):
        tk = w_right * ((Bp ** k) * (Ap ** (-3 - k)) + (Bm ** k) * (Am ** (-3 - k)))
        totals[k] += e1 * tk

    I0, I1, I2, I3 = [coeffs[k] * totals[k] for k in range(4)]
    m1 = I1 / I0
    m2 = I2 / I0
    m3 = I3 / I0
    d2 = m2 - m1 * m1
    d3 = m3 - 3 * m1 * m2 + 2 * m1 ** 3
    R = (d3 * d3) / (4 * d2 ** 3)
    return R, d2, d3


def fmt_iv(x, digits=12):
    return f"[{mp.nstr(mp.mpf(x.a), digits)}, {mp.nstr(mp.mpf(x.b), digits)}]"


def main():
    cases = [
        ("p = 3/2 (q = 3)",   3, 2,  5, 4,  1, 1, iv.mpf(3) / 4, 1200, 1e-9, 1e-9),
        ("p = 3   (q = 3/2)", 3, 1, 10, 9, -1, 1, iv.mpf(3) / 4, 2400, 1e-10, 1e-10),
        ("p = 4   (q = 4/3)", 4, 1, 10, 9, -1, 1, iv.mpf(4) / 5, 2400, 1e-10, 1e-10),
    ]
    print("=== Rigorous interval-arithmetic (mpmath.iv) counterexamples ===")
    for label, pn, pd, t, x1, h0, h1, kp, n_left, eps0, eps1 in cases:
        R, d2, d3 = certify_axis_ratio(pn, pd, t, x1, h0, h1, n_left=n_left, eps0=eps0, eps1=eps1)
        diff = R - kp
        width = mp.mpf(R.b) - mp.mpf(R.a)
        status = "CERTIFIED VIOLATION (R.lo > kappa)" if diff.a > 0 else "INCONCLUSIVE"
        print(f"{label}, w=({t}, {x1}, 0), h=({h0}, {h1}, 0), kappa={mp.nstr(mp.mpf(kp.a), 8)}")
        print(f"  D2    in {fmt_iv(d2, 12)}")
        print(f"  D3    in {fmt_iv(d3, 12)}")
        print(f"  R     in {fmt_iv(R, 14)}  (width={mp.nstr(width, 4)})")
        print(f"  R-kap >= {mp.nstr(mp.mpf(diff.a), 10)}  -->  {status}\n")


if __name__ == "__main__":
    main()
