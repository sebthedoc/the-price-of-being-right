#!/usr/bin/env python3
"""Independent exact algebraic verifier for the length-38 ternary Legendre pair
and its induced Butson Hadamard matrix BH(6, 78) (Kotsireas-Liu-Winterhof,
arXiv:2611.31067v1, Theorem 5 Part I and Corollary 6).

Zero floating-point arithmetic is used anywhere in this script.
All calculations are performed exactly in Z[xi_6], where xi_6 = e^{2 pi i / 6}
satisfies the cyclotomic relation Phi_6(x) = x^2 - x + 1 = 0, i.e., xi_6^2 = xi_6 - 1.
Note that xi_3 = xi_6^2 = xi_6 - 1, and -1 = xi_6^3.
"""

L = 38
ORDER = 2 * L + 2  # 78

# Exponent words over {0, 1, 2} representing c_j = xi_3^{r_j} = xi_6^{2 * r_j}.
A_WORD = "11222112120002202101022110010212021001"
B_WORD = "11101120001201220202220201011021120221"

# Exact arithmetic in Z[xi_6] represented as (a, b) = a + b * xi_6, with xi_6^2 = xi_6 - 1.
POW6 = [
    (1, 0),    # xi_6^0 = 1
    (0, 1),    # xi_6^1 = xi_6
    (-1, 1),   # xi_6^2 = xi_6 - 1 = xi_3
    (-1, 0),   # xi_6^3 = -1
    (0, -1),   # xi_6^4 = -xi_6 = xi_3^2? No: xi_3^2 = -1 - xi_3 = -xi_6
    (1, -1),   # xi_6^5 = 1 - xi_6 = conj(xi_6)
]


def z6_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z6_mul(x, y):
    # (a + b*xi_6)(c + d*xi_6) = ac + (ad+bc)*xi_6 + bd*(xi_6 - 1)
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


def z6_conj(x):
    # conj(xi_6) = xi_6^{-1} = 1 - xi_6
    # conj(a + b*xi_6) = a + b*(1 - xi_6) = (a + b) - b*xi_6
    a, b = x
    return (a + b, -b)


def circulant_exps(seq):
    """Circulant matrix C(seq) with entry (i, j) = seq[(j - i) mod L]."""
    n = len(seq)
    return [[seq[(j - i) % n] for j in range(n)] for i in range(n)]


def main():
    assert len(A_WORD) == L and len(B_WORD) == L
    assert set(A_WORD).issubset({"0", "1", "2"})
    assert set(B_WORD).issubset({"0", "1", "2"})

    A = [int(ch) for ch in A_WORD]
    B = [int(ch) for ch in B_WORD]

    # 1. Verify exact lengths and alphabet
    assert len(A) == 38 and len(B) == 38
    assert all(r in (0, 1, 2) for r in A)
    assert all(r in (0, 1, 2) for r in B)

    # 2. Verify symbol compositions (12, 13, 13) and normalized sums alpha = beta = -1
    comp_A = tuple(A.count(r) for r in range(3))
    comp_B = tuple(B.count(r) for r in range(3))
    assert comp_A == (12, 13, 13), f"comp_A={comp_A}"
    assert comp_B == (12, 13, 13), f"comp_B={comp_B}"

    sum_A = (0, 0)
    sum_B = (0, 0)
    for r in A:
        sum_A = z6_add(sum_A, POW6[(2 * r) % 6])
    for r in B:
        sum_B = z6_add(sum_B, POW6[(2 * r) % 6])
    assert sum_A == (-1, 0), f"sum_A={sum_A}"
    assert sum_B == (-1, 0), f"sum_B={sum_B}"

    # 3. Verify exact difference counts (24, 26, 26) and PAF(A,s)+PAF(B,s) = -2 in Z[xi_3] subset Z[xi_6]
    # Also check basis Z[xi_3] with (u, v) = u + v*xi_3 directly.
    xi3_basis = [(1, 0), (0, 1), (-1, -1)]
    for s in range(1, L):
        counts = [0, 0, 0]
        paf_sum_z6 = (0, 0)
        for j in range(L):
            da = (A[j] - A[(j + s) % L]) % 3
            db = (B[j] - B[(j + s) % L]) % 3
            counts[da] += 1
            counts[db] += 1
            paf_sum_z6 = z6_add(paf_sum_z6, z6_mul(POW6[(2 * A[j]) % 6], z6_conj(POW6[(2 * A[(j + s) % L]) % 6])))
            paf_sum_z6 = z6_add(paf_sum_z6, z6_mul(POW6[(2 * B[j]) % 6], z6_conj(POW6[(2 * B[(j + s) % L]) % 6])))
        assert tuple(counts) == (24, 26, 26), f"lag {s}: counts={counts}"
        paf_z3 = (
            sum(counts[r] * xi3_basis[r][0] for r in range(3)),
            sum(counts[r] * xi3_basis[r][1] for r in range(3)),
        )
        assert paf_z3 == (-2, 0), f"lag {s}: paf_z3={paf_z3}"
        assert paf_sum_z6 == (-2, 0), f"lag {s}: paf_sum_z6={paf_sum_z6}"

    # Verify PAF(A, 0) + PAF(B, 0) = 2 * L = 76
    paf0 = 0
    for j in range(L):
        assert z6_mul(POW6[(2 * A[j]) % 6], z6_conj(POW6[(2 * A[j]) % 6])) == (1, 0)
        assert z6_mul(POW6[(2 * B[j]) % 6], z6_conj(POW6[(2 * B[j]) % 6])) == (1, 0)
        paf0 += 2
    assert paf0 == 2 * L

    # 4. Verify half-frequency Theorem 8 values
    half_freq = {}
    for name, S in (("A", A), ("B", B)):
        even = [sum(1 for j in range(0, L, 2) if S[j] == r) for r in range(3)]
        odd = [sum(1 for j in range(1, L, 2) if S[j] == r) for r in range(3)]
        d = [even[r] - odd[r] for r in range(3)]
        Q = d[0] * d[0] + d[0] * d[1] + d[1] * d[1]
        assert sum(d) == 0 and d[0] % 2 == 0 and d[1] % 2 == 1 and d[2] % 2 == 1
        assert Q > 0 and Q % 2 == 1
        half_freq[name] = (even, odd, d, Q, 3 * Q)
    assert half_freq["A"][3] + half_freq["B"][3] == 26
    assert half_freq["A"][4] + half_freq["B"][4] == 78

    # 5. Explicitly construct BH(6, 78) using Theorem 5 Part I and Corollary 6
    # Parameters for k = p = 3, alpha = beta = -1:
    # zeta = xi_6 = POW6[1] (exp 1)
    # z = 1 (exp 0)
    # w = xi_6^{-1} = xi_6^5 (exp 5)
    # conj(w) = xi_6^1 (exp 1)
    # -conj(z) = -1 = xi_6^3 (exp 3)
    # -xi_6 = xi_6^4 (exp 4)
    # conj(xi_6) = xi_6^5 (exp 5)
    # -conj(xi_6) = xi_6^2 (exp 2)
    CA_exp = [[(2 * e) % 6 for e in row] for row in circulant_exps(A)]
    CB_exp = [[(2 * e) % 6 for e in row] for row in circulant_exps(B)]

    # Matrix entries stored as exponents in {0, 1, 2, 3, 4, 5} of xi_6.
    H = [[0] * ORDER for _ in range(ORDER)]

    # Top-left 2x2
    H[0][0] = 0  # z = 1
    H[0][1] = 5  # w = xi_6^5
    H[1][0] = 1  # conj(w) = xi_6
    H[1][1] = 3  # -conj(z) = -1 = xi_6^3

    # Top-right 2 x 2L
    for j in range(L):
        H[0][2 + j] = 0      # 1
        H[0][2 + L + j] = 0  # 1
        H[1][2 + j] = 1      # xi_6
        H[1][2 + L + j] = 4  # -xi_6

    # Bottom-left 2L x 2
    for i in range(L):
        H[2 + i][0] = 0      # 1
        H[2 + i][1] = 5      # conj(xi_6)
        H[2 + L + i][0] = 0  # 1
        H[2 + L + i][1] = 2  # -conj(xi_6)

    # Bottom-right 2L x 2L: [[C(A), C(B)], [C(conj(B))^T, -C(conj(A))^T]]
    # Entry (i, j) of C(conj(B))^T is conj(C(B)_{j, i}) = exp (-CB_exp[j][i]) mod 6
    # Entry (i, j) of -C(conj(A))^T is -conj(C(A)_{j, i}) = exp (3 - CA_exp[j][i]) mod 6
    for i in range(L):
        for j in range(L):
            H[2 + i][2 + j] = CA_exp[i][j]
            H[2 + i][2 + L + j] = CB_exp[i][j]
            H[2 + L + i][2 + j] = (-CB_exp[j][i]) % 6
            H[2 + L + i][2 + L + j] = (3 - CA_exp[j][i]) % 6

    # Verify all entries are 6th roots of unity (exponents in {0..5})
    for i in range(ORDER):
        for j in range(ORDER):
            assert H[i][j] in (0, 1, 2, 3, 4, 5)

    # Exact orthogonality check H * H* = 78 * I_78 in Z[xi_6]
    # Note: xi_6^a * conj(xi_6^b) = xi_6^{(a - b) mod 6}.
    # Summing counts c_0..c_5, exact value in Z[xi_6] is exact integer using POW6.
    for i in range(ORDER):
        row_i = H[i]
        for j in range(ORDER):
            row_j = H[j]
            s0 = 0
            s1 = 0
            for k in range(ORDER):
                v = POW6[(row_i[k] - row_j[k]) % 6]
                s0 += v[0]
                s1 += v[1]
            expected = (ORDER, 0) if i == j else (0, 0)
            assert (s0, s1) == expected, f"H H* entry ({i}, {j}) = {(s0, s1)}, expected {expected}"

    print("PASS: exact verification complete (zero floating point).")
    print(f"Lengths: len(A)={len(A)}, len(B)={len(B)}, alphabet={{0,1,2}}")
    print(f"Compositions: A={comp_A}, B={comp_B}, sums in Z[xi_6]: A={sum_A}, B={sum_B}")
    print(f"All lags s=1..{L-1}: (N_0, N_1, N_2) = (24, 26, 26), PAF(A,s)+PAF(B,s) = (-2, 0)")
    for name in ("A", "B"):
        even, odd, d, Q, psd = half_freq[name]
        print(f"Half-freq {name}: even={even}, odd={odd}, d={d}, Q={Q}, PSD(19)={psd}")
    print(f"BH(6, {ORDER}) constructed via Theorem 5 Part I + Corollary 6.")
    print(f"Exact check: all {ORDER}x{ORDER} = {ORDER*ORDER} entries of H H* equal {ORDER} * I_{ORDER} in Z[xi_6].")


if __name__ == "__main__":
    main()
