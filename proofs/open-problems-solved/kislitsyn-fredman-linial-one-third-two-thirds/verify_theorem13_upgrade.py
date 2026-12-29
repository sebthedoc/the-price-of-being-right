"""Numerical verification of the localized middle-event injection (Lemma A),
the sharp minimal-element displacement bound, and the improved Theorem 1.3
constants relative to arXiv:2609.30888v2.
"""

from collections import defaultdict
from math import comb, sqrt
import random


def closure(n, edges):
    reach = [0] * n
    for u, v in edges:
        reach[u] |= 1 << v
    for k in range(n):
        rk = reach[k]
        for i in range(n):
            if (reach[i] >> k) & 1:
                reach[i] |= rk
    return reach


def is_dag(n, reach):
    return all(((reach[i] >> i) & 1) == 0 for i in range(n))


def lin_exts(n, reach):
    preds = [0] * n
    for u in range(n):
        for v in range(n):
            if (reach[u] >> v) & 1:
                preds[v] |= 1 << u
    res = []

    def bt(used, cur):
        if len(cur) == n:
            res.append(tuple(cur))
            return
        for v in range(n):
            if not ((used >> v) & 1) and (preds[v] & ~used) == 0:
                cur.append(v)
                bt(used | (1 << v), cur)
                cur.pop()

    bt(0, [])
    return res


def pi_of(n, reach, v):
    return sum(
        1
        for u in range(n)
        if u != v and not ((reach[u] >> v) & 1) and not ((reach[v] >> u) & 1)
    )


def max_pi(n, reach):
    return max(pi_of(n, reach, v) for v in range(n))


def is_connected_incomp(n, reach):
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if (
                v not in seen
                and v != u
                and not ((reach[u] >> v) & 1)
                and not ((reach[v] >> u) & 1)
            ):
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def check_constants():
    c_bft = (5 - sqrt(5)) / 10
    c = (7 * sqrt(5) - 1) / 4

    def f_func(s):
        return max(3.5 * s, 3.5 * sqrt(s * s + 0.25) - 0.25)

    slope_90 = (c - f_func(0.9)) / 0.1
    l24_90 = 2 * (9 + c) / slope_90
    assert l24_90 < 8.2
    assert 4 * l24_90 < 33.0
    print(f"C_BFT = {c_bft:.12f}, L24(s0=0.9) = {l24_90:.10f}, 4*L24 = {4*l24_90:.10f}")
    for d in [2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20]:
        m_d = 2 ** (2 * d - 2) + comb(2 * d - 2, d - 1) - 1
        eta_new = 1.0 / (33 * (d + 1) * m_d)
        eta_old = (d + 1) ** (-3 * (d + 1)) / 12.0
        rs_ratio = (5 + 3 * sqrt(5)) * eta_new / (2 * c_bft)
        assert rs_ratio < 0.1
        assert eta_new < 1.0 / (6 * (d + 1))
        assert c_bft - eta_new > 0.25
        print(
            f"D={d:2d}: M_D={m_d:12d}  eta_old={eta_old:.3e}  eta_new={eta_new:.3e}  "
            f"ratio={eta_new/eta_old:.2e}"
        )


def check_bijection(trials=400, seed=42):
    rng = random.Random(seed)
    checked_triples = 0
    checked_d1 = 0
    max_fiber_ratio = 0.0

    for _ in range(trials):
        n = rng.randint(4, 7)
        p = rng.uniform(0.15, 0.7)
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        reach = closure(n, edges)
        d = max_pi(n, reach)
        if d < 2:
            continue
        if is_connected_incomp(n, reach):
            exts = lin_exts(n, reach)
            heights = [sum(ext.index(v) + 1 for ext in exts) / len(exts) for v in range(n)]
            v1 = min(range(n), key=lambda v: heights[v])
            d1 = heights[v1] - 1.0
            assert d1 + 1e-12 >= 1.0 / (d + 1)
            checked_d1 += 1

        for _ in range(5):
            x, y, w = rng.sample(range(n), 3)
            if ((reach[x] >> y) & 1) or ((reach[y] >> x) & 1):
                continue
            edges_q = edges + [(y, w), (w, x)]
            reach_q = closure(n, edges_q)
            if not is_dag(n, reach_q):
                continue
            edges_p1 = edges + [(y, x)]
            reach_p1 = closure(n, edges_p1)
            nodes_r1 = [v for v in range(n) if v != w]
            idx = {v: i for i, v in enumerate(nodes_r1)}
            n1 = n - 1
            edges_r1 = [
                (idx[u], idx[v])
                for u in nodes_r1
                for v in nodes_r1
                if u != v and ((reach_p1[u] >> v) & 1)
            ]
            reach_r1 = closure(n1, edges_r1)
            x1, y1 = idx[x], idx[y]
            iw = [idx[u] for u in nodes_r1 if (reach_p1[u] >> w) & 1]
            fw = [idx[u] for u in nodes_r1 if (reach_p1[w] >> u) & 1]
            a_set = [
                u for u in iw if not ((reach_r1[u] >> x1) & 1) and not ((reach_r1[x1] >> u) & 1)
            ]
            b_set = [
                u for u in fw if not ((reach_r1[u] >> y1) & 1) and not ((reach_r1[y1] >> u) & 1)
            ]
            edges_r1p = list(edges_r1) + [(a, x1) for a in a_set] + [(y1, b) for b in b_set]
            reach_r1p = closure(n1, edges_r1p)
            assert is_dag(n1, reach_r1p)
            exts_r1 = lin_exts(n1, reach_r1)
            exts_r1p = set(lin_exts(n1, reach_r1p))
            fibers = defaultdict(int)
            for g in exts_r1:
                pos = {v: i for i, v in enumerate(g)}
                sa = [v for v in g if v in a_set and pos[v] > pos[x1]]
                sb = [v for v in g if v in b_set and pos[v] < pos[y1]]
                assert not (sa and sb)
                if sa:
                    vstar = sa[-1]
                    assert pos[vstar] - pos[x1] <= 2 * d - 2
                    sa_s = set(sa)
                    rest = [v for v in g if v not in sa_s]
                    xi = rest.index(x1)
                    h = tuple(rest[:xi] + sa + rest[xi:])
                    k = len(sa)
                    hx = h.index(x1)
                    assert list(h[hx - k : hx]) == sa
                    gx = hx - k
                    assert all(gx + 1 <= pos[v] <= gx + 2 * d - 2 for v in sa)
                elif sb:
                    ustar = sb[0]
                    assert pos[y1] - pos[ustar] <= 2 * d - 2
                    sb_s = set(sb)
                    rest = [v for v in g if v not in sb_s]
                    yi = rest.index(y1)
                    h = tuple(rest[: yi + 1] + sb + rest[yi + 1 :])
                    k = len(sb)
                    hy = h.index(y1)
                    assert list(h[hy + 1 : hy + 1 + k]) == sb
                    gy = hy + k
                    assert all(gy - (2 * d - 2) <= pos[v] <= gy - 1 for v in sb)
                else:
                    h = g
                assert h in exts_r1p
                fibers[h] += 1
            m_d = 2 ** (2 * d - 2) + comb(2 * d - 2, d - 1) - 1
            max_fib = max(fibers.values())
            assert max_fib <= m_d
            exts_p1 = lin_exts(n, reach_p1)
            exts_q1 = lin_exts(n, reach_q)
            assert len(exts_q1) >= len(exts_r1p)
            assert len(exts_p1) <= (d + 1) * len(exts_r1)
            max_fiber_ratio = max(max_fiber_ratio, max_fib / m_d)
            checked_triples += 1

    print(
        f"PASS: checked_d1={checked_d1}, checked_triples={checked_triples}, "
        f"max_fiber_ratio={max_fiber_ratio:.4f}"
    )


if __name__ == "__main__":
    check_constants()
    check_bijection()
