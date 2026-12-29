#!/usr/bin/env python3
"""Independent exact verifier for ternary Legendre pairs of length 38."""

import cmath
import math

L = 38
A = [1, 1, 2, 2, 2, 1, 1, 2, 1, 2, 0, 0, 0, 2, 2, 0, 2, 1, 0,
     1, 0, 2, 2, 1, 1, 0, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1]
B = [1, 1, 1, 0, 1, 1, 2, 0, 0, 0, 1, 2, 0, 1, 2, 2, 0, 2, 0,
     2, 2, 2, 0, 2, 0, 1, 0, 1, 1, 0, 2, 1, 1, 2, 0, 2, 2, 1]

def main():
    assert len(A) == L and len(B) == L
    assert all(x in (0, 1, 2) for x in A)
    assert all(x in (0, 1, 2) for x in B)

    cA = [A.count(r) for r in range(3)]
    cB = [B.count(r) for r in range(3)]
    assert cA == [12, 13, 13], f"Unexpected composition for A: {cA}"
    assert cB == [12, 13, 13], f"Unexpected composition for B: {cB}"

    # Exact Z[xi_3] basis representation: (x, y) denotes x + y*xi_3, xi_3^2 = -1 - xi_3.
    basis = [(1, 0), (0, 1), (-1, -1)]
    for s in range(1, L):
        counts = [0, 0, 0]
        for j in range(L):
            counts[(A[j] - A[(j + s) % L]) % 3] += 1
            counts[(B[j] - B[(j + s) % L]) % 3] += 1
        assert counts == [24, 26, 26], f"Lag {s}: got {counts}"
        z0 = sum(counts[r] * basis[r][0] for r in range(3))
        z1 = sum(counts[r] * basis[r][1] for r in range(3))
        assert (z0, z1) == (-2, 0), f"Lag {s}: got {(z0, z1)}"

    # Half-frequency check (Theorem 8 of arXiv:2611.31067v1)
    for name, S in (("A", A), ("B", B)):
        e = [sum(1 for j in range(0, L, 2) if S[j] == r) for r in range(3)]
        o = [sum(1 for j in range(1, L, 2) if S[j] == r) for r in range(3)]
        d = [e[r] - o[r] for r in range(3)]
        Q = d[0] * d[0] + d[0] * d[1] + d[1] * d[1]
        print(f"{name}: composition={[S.count(r) for r in range(3)]}, even={e}, odd={o}, d={d}, Q={Q}, PSD(19)={3*Q}")

    # Floating-point PSD cross-check
    xi3 = cmath.exp(2j * math.pi / 3)
    max_err = 0.0
    for s in range(1, L):
        xiL = cmath.exp(2j * math.pi * s / L)
        valA = sum((xi3 ** A[j]) * (xiL ** j) for j in range(L))
        valB = sum((xi3 ** B[j]) * (xiL ** j) for j in range(L))
        psd_sum = (valA * valA.conjugate() + valB * valB.conjugate()).real
        max_err = max(max_err, abs(psd_sum - (2 * L + 2)))
    assert max_err < 1e-10, f"PSD residual too large: {max_err}"

    print(f"OK: verified length-{L} ternary Legendre pair for all {L - 1} nonzero lags.")
    print(f"Max floating-point PSD residual: {max_err:.3e}")

if __name__ == "__main__":
    main()
