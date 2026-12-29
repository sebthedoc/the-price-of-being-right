#!/usr/bin/env python3
"""Completely independent high-precision mpmath verification of Chares's conjecture violations.

Directly computes U_p(w) = log int_{B_q^2} (w_0 + u_1 w_1 + u_2 w_2)^{-3} du
and differentiates phi(alpha) = U_p(w + alpha * h) directly using high-precision
central finite differences AND exact analytic moment differentiation,
in 50-digit mpmath arithmetic!
"""
import mpmath as mp

mp.mp.dps = 50


def dual_q(p):
    return p / (p - 1)


def kappa(p):
    if p <= 2:
        return p / (2 * p - 1)
    return p / (p + 1)


def I_2d_exact(p, t, x1, x2):
    """Exact 2D integral I(t, x) = int_{B_q^2} (t + u1*x1 + u2*x2)^{-3} du1 du2
    computed directly as an iterated 2D integral:
      u1 in [-1, 1], u2 in [-(1-|u1|^q)^{1/q}, (1-|u1|^q)^{1/q}].
    The inner integral of (A + x2*u2)^{-3} du2 is ELEMENTARY!
      int_{-b}^{b} (A + x2 u2)^{-3} du2 = (1 / (2 x2)) * ( (A - x2 b)^{-2} - (A + x2 b)^{-2} )
                                         = 2 A b / (A^2 - x2^2 b^2)^2   (valid even when x2 = 0!)
    """
    q = dual_q(p)
    inv_q = mp.mpf(1) / q

    def integrand(u1):
        b = (1 - abs(u1) ** q) ** inv_q
        A = t + x1 * u1
        denom = A * A - (x2 * b) ** 2
        return 2 * A * b / (denom * denom)

    # Split at 0 to handle |u1|^q non-smoothness
    return mp.quad(integrand, [-1, 0, 1])


def U_2d(p, t, x1, x2):
    return mp.log(I_2d_exact(p, t, x1, x2))


def check_point(p_val, w, h):
    p = mp.mpf(p_val)
    t, x1, x2 = [mp.mpf(c) for c in w]
    h0, h1, h2 = [mp.mpf(c) for c in h]
    kp = kappa(p)

    # Method 1: Exact analytic differentiation under the 2D->1D integral I_2d_exact!
    # Wait: let's do both Method 1 (finite diff on U_2d) AND Method 2 (exact analytic moments of I_2d_exact).
    eps = mp.mpf('1e-8')

    def f(a):
        return U_2d(p, t + a * h0, x1 + a * h1, x2 + a * h2)

    # 4th-order central finite differences for f''(0) and f'''(0) with eps = 1e-8 at dps = 50 -> ~1e-32 accuracy!
    f0 = f(0)
    fp1 = f(eps)
    fm1 = f(-eps)
    fp2 = f(2 * eps)
    fm2 = f(-2 * eps)

    d2_fd = (-fp2 + 16 * fp1 - 30 * f0 + 16 * fm1 - fm2) / (12 * eps ** 2)
    d3_fd = (fp2 - 2 * fp1 + 2 * fm1 - fm2) / (2 * eps ** 3)
    R_fd = (d3_fd ** 2) / (4 * d2_fd ** 3)

    # Method 2: Analytic differentiation of inner-integrated formula for x2 = 0 (super clean!)
    # When x2 = 0, h2 = 0:
    #   I(alpha) = int_{-1}^{1} 2 (1 - |u1|^q)^{1/q} / ( (t+a*h0) + (x1+a*h1) u1 )^3 du1
    #            = 4 int_0^1 (1 - u^q)^{1/q} * ( ... ) du  (combining +u and -u)
    if x2 == 0 and h2 == 0:
        q = dual_q(p)
        inv_q = mp.mpf(1) / q
        # Compute I0, I1, I2, I3 directly via exact derivatives of (A + a B)^{-3}
        def mom(k):
            coeff = [1, -3, 12, -60][k]
            def g(u):
                b = (1 - abs(u) ** q) ** inv_q
                A = t + x1 * u
                B = h0 + h1 * u
                return 2 * b * (B ** k) * (A ** (-3 - k))
            return coeff * mp.quad(g, [-1, 0, 1])
        I0 = mom(0)
        I1 = mom(1)
        I2 = mom(2)
        I3 = mom(3)
        d2_an = I2 / I0 - (I1 / I0) ** 2
        d3_an = I3 / I0 - 3 * I1 * I2 / (I0 ** 2) + 2 * (I1 / I0) ** 3
        R_an = (d3_an ** 2) / (4 * d2_an ** 3)
    else:
        R_an = None
        d2_an = None
        d3_an = None

    print(f"p = {p_val}, w = {w}, h = {h}")
    print(f"  kappa(p)     = {mp.nstr(kp, 20)}")
    print(f"  FD:  D2      = {mp.nstr(d2_fd, 20)}")
    print(f"       D3      = {mp.nstr(d3_fd, 20)}")
    print(f"       R_fd    = {mp.nstr(R_fd, 20)}")
    print(f"       R - kap = {mp.nstr(R_fd - kp, 12)}")
    if R_an is not None:
        print(f"  AN:  D2      = {mp.nstr(d2_an, 20)}")
        print(f"       D3      = {mp.nstr(d3_an, 20)}")
        print(f"       R_an    = {mp.nstr(R_an, 20)}")
        print(f"       |FD-AN| = {mp.nstr(abs(R_fd - R_an), 6)}")
    print()


if __name__ == '__main__':
    print("=== Sanity check at p = 2 ===")
    check_point(2, (1, mp.mpf('0.9'), 0), (1, -1, 0))
    check_point(2, (1, mp.mpf('0.9'), 0), (0, 1, 0))

    print("=== Independent test at p = 3, x = (0.9, 0) ===")
    check_point(3, (1, mp.mpf('0.9'), 0), (1, 1, 0))
    check_point(3, (1, mp.mpf('0.9'), 0), (0, 1, 0))
    check_point(3, (1, mp.mpf('0.9'), 0), (1, 0, 0))
    check_point(3, (1, mp.mpf('0.9'), 0), (-1, 1, 0))

    print("=== Independent test at p = 3/2, x = (0.9, 0) ===")
    check_point(mp.mpf(3) / 2, (1, mp.mpf('0.9'), 0), (1, 1, 0))
    check_point(mp.mpf(3) / 2, (1, mp.mpf('0.9'), 0), (0, 1, 0))
    check_point(mp.mpf(3) / 2, (1, mp.mpf('0.9'), 0), (-1, 1, 0))

    print("=== Independent test at p = 4, x = (0.9, 0) ===")
    check_point(4, (1, mp.mpf('0.9'), 0), (0, 1, 0))
    check_point(4, (1, mp.mpf('0.9'), 0), (1, 1, 0))
    check_point(4, (1, mp.mpf('0.9'), 0), (-1, 1, 0))
