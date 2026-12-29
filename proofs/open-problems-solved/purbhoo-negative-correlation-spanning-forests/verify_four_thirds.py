"""Exact rational verification of the Theta = 4/3 bound for Purbhoo (arXiv:2612.21051v1).

Verifies both Certificate 1 (zero auxiliary variables, theta = (3/4, 1, 1, 1))
and Certificate 2 (two auxiliary variables, theta = (1, 1, 1, 3/4)) on all 15
set partitions of {1, 2, 3, 4} with e = {1, 2}, f = {3, 4}.
"""
from fractions import Fraction


def set_partitions(items):
    if len(items) == 1:
        yield [items]
        return
    first = items[0]
    for rest in set_partitions(items[1:]):
        for i, block in enumerate(rest):
            yield rest[:i] + [[first] + block] + rest[i + 1 :]
        yield [[first]] + rest


def block_of(pi, v):
    for i, block in enumerate(pi):
        if v in block:
            return i
    raise ValueError(f"vertex {v} not found")


def part_str(pi):
    ordered = sorted((sorted(b) for b in pi), key=lambda b: b[0])
    return "{" + ",".join("".join(str(x + 1) for x in b) for b in ordered) + "}"


def f0_coeffs(pi):
    b0, b1 = block_of(pi, 0), block_of(pi, 1)
    b2, b3 = block_of(pi, 2), block_of(pi, 3)
    if b0 == b1 and b2 == b3:
        return (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
    if b0 == b1:
        return (Fraction(0), Fraction(0), Fraction(1), Fraction(1))
    if b2 == b3:
        return (Fraction(0), Fraction(1), Fraction(0), Fraction(1))
    if frozenset([b0, b1]) == frozenset([b2, b3]):
        return (Fraction(0), Fraction(1), Fraction(1), Fraction(1))
    return (Fraction(1), Fraction(1), Fraction(1), Fraction(1))


def det_frac(mat):
    n = len(mat)
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = a[r][col] / pv
            for c in range(col, n):
                a[r][c] -= fac * a[col][c]
    return det


def contract(vec, pi):
    return [sum(vec[x] for x in block) for block in pi]


def check_certificate_1(parts):
    ve = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    vf = [Fraction(0), Fraction(0), Fraction(1), Fraction(-1)]
    theta = (Fraction(3, 4), Fraction(1), Fraction(1), Fraction(1))
    for pi in parts:
        k = len(pi)
        ce = contract(ve, pi)
        cf = contract(vf, pi)

        def eval_det(ye, yf):
            m = [
                [
                    Fraction(1 if i == j else 0)
                    + Fraction(1, 2) * ye * ce[i] * ce[j]
                    + Fraction(1, 2) * yf * cf[i] * cf[j]
                    for j in range(k)
                ]
                for i in range(k)
            ]
            return det_frac(m)

        f00, f10, f01, f11 = eval_det(0, 0), eval_det(1, 0), eval_det(0, 1), eval_det(1, 1)
        a, b, c, d = f11 - f10 - f01 + f00, f10 - f00, f01 - f00, f00
        fa, fb, fc, fd = f0_coeffs(pi)
        assert a >= theta[0] * fa
        assert b <= theta[1] * fb
        assert c <= theta[2] * fc
        assert d >= theta[3] * fd
        assert b * c >= a * d
        print(f"C1 {part_str(pi):<12} ({a}, {b}, {c}, {d})  F0=({fa},{fb},{fc},{fd})")
    ratio = (theta[1] * theta[2]) / (theta[0] * theta[3])
    assert ratio == Fraction(4, 3)
    print(f"Certificate 1 PASS: theta={theta}, Theta={ratio}\n")


def check_certificate_2(parts, t=Fraction(1, 2)):
    ve = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    vf = [Fraction(0), Fraction(0), Fraction(1), Fraction(-1)]
    v1 = [Fraction(0), Fraction(1), Fraction(1), Fraction(0)]
    u2 = [Fraction(0), Fraction(1), Fraction(0), Fraction(0)]
    u3 = [Fraction(0), Fraction(0), Fraction(1), Fraction(0)]
    theta = (Fraction(1), Fraction(1), Fraction(1), Fraction(3, 4))
    for pi in parts:
        k = len(pi)
        ce = contract(ve, pi)
        cf = contract(vf, pi)
        c1 = contract(v1, pi)
        cu2 = contract(u2, pi)
        cu3 = contract(u3, pi)

        def eval_psi(ye, yf):
            m0 = [
                [
                    Fraction(1 if i == j else 0)
                    + t * cu2[i] * cu2[j]
                    + (1 - t) * cu3[i] * cu3[j]
                    + ye * ce[i] * ce[j]
                    + yf * cf[i] * cf[j]
                    for j in range(k)
                ]
                for i in range(k)
            ]
            m1 = [[m0[i][j] + c1[i] * c1[j] for j in range(k)] for i in range(k)]
            return Fraction(1, 4) * (det_frac(m1) - det_frac(m0))

        f00, f10, f01, f11 = eval_psi(0, 0), eval_psi(1, 0), eval_psi(0, 1), eval_psi(1, 1)
        a, b, c, d = f11 - f10 - f01 + f00, f10 - f00, f01 - f00, f00
        fa, fb, fc, fd = f0_coeffs(pi)
        assert a >= theta[0] * fa
        assert b <= theta[1] * fb
        assert c <= theta[2] * fc
        assert d >= theta[3] * fd
        assert b * c >= a * d
        print(f"C2 {part_str(pi):<12} ({a}, {b}, {c}, {d})  F0=({fa},{fb},{fc},{fd})")
    ratio = (theta[1] * theta[2]) / (theta[0] * theta[3])
    assert ratio == Fraction(4, 3)
    print(f"Certificate 2 (t={t}) PASS: theta={theta}, Theta={ratio}\n")


if __name__ == "__main__":
    all_parts = sorted(set_partitions([0, 1, 2, 3]), key=lambda p: (len(p), part_str(p)))
    assert len(all_parts) == 15
    check_certificate_1(all_parts)
    check_certificate_2(all_parts, t=Fraction(0))
    check_certificate_2(all_parts, t=Fraction(1, 2))
