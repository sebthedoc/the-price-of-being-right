"""Self-contained zero-float exact rational certificate for the 5-chord
overlapping-chord gadget m = 9, p = 5, chords = (0,3),(1,5),(2,7),(4,8),(6,9),
H = 3, k = 6, raising the constant Price of Stability lower bound in undirected
Shapley network design games to 8,220,618,327 / 3,430,544,777.

Requires only the Python standard library (fractions, math).
"""

from fractions import Fraction
import math


def make_gadget(m, chords):
    edges = [(j, j + 1) for j in range(m)] + list(chords)
    edge_idx = {}
    adj = [[] for _ in range(m + 1)]
    for idx, (u, v) in enumerate(edges):
        edge_idx[(u, v)] = idx
        edge_idx[(v, u)] = idx
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    return edges, edge_idx, adj


def simple_paths(adj, s, t):
    res = []

    def dfs(u, path, visited):
        if u == t:
            res.append(tuple(path))
            return
        for v, _ in adj[u]:
            if v not in visited:
                visited.add(v)
                path.append(v)
                dfs(v, path, visited)
                path.pop()
                visited.remove(v)

    dfs(s, [s], {s})
    return res


def path_edges(edge_idx, vp):
    return frozenset(edge_idx[(vp[i], vp[i + 1])] for i in range(len(vp) - 1))


def is_proper(vp1, vp2):
    pos2 = {v: i for i, v in enumerate(vp2)}
    common = [(i, pos2[v]) for i, v in enumerate(vp1) if v in pos2]
    if len(common) <= 1:
        return True
    for k in range(len(common) - 1):
        i1, j1 = common[k]
        i2, j2 = common[k + 1]
        if i2 != i1 + 1 or abs(j2 - j1) != 1:
            return False
    return True


def enumerate_configs(m, chords):
    edges, edge_idx, adj = make_gadget(m, chords)
    p = len(chords)
    chord_paths = [simple_paths(adj, s, t) for s, t in chords]
    ext_paths = simple_paths(adj, 0, m)
    profiles = []

    def bt(r, chosen):
        if r == p:
            profiles.append(tuple(chosen))
            return
        for vp in chord_paths[r]:
            if all(is_proper(vp, prev) for prev in chosen):
                chosen.append(vp)
                bt(r + 1, chosen)
                chosen.pop()

    bt(0, [])
    ext_pairs = []
    for prof in profiles:
        for vex in ext_paths:
            if all(is_proper(vex, vp) for vp in prof):
                ext_pairs.append((prof, vex))
    return edges, edge_idx, profiles, ext_pairs, chord_paths, ext_paths


def verify_uniform_exact(m, p, H, eidx, profs, ext_pairs, w0, a0, w1, a1):
    """ZERO-FLOAT exact Fraction simultaneous witness check."""
    E = m + p
    assert len(w0) == E and len(w1) == E
    assert all(isinstance(v, Fraction) and v > 0 for v in w0 + [a0])
    assert all(isinstance(v, Fraction) and v > 0 for v in w1 + [a1])
    assert sum(w0[:m]) == 1 and sum(w1[:m]) == 1
    assert a0 < 1 and a1 < 1

    # Exact p = 5, k = 6 chord-confinement guard:
    # y_r / (6 * alpha) < (k - 1) / (k * p) = 5 / 30 = 1 / 6, i.e., y_r < alpha.
    assert all(w0[m + r] < a0 for r in range(p))
    assert all(w1[m + r] < a1 for r in range(p))

    def make_load(ep, ex, h):
        load = [1 if e < m else 0 for e in range(E)]
        for es in ep:
            for e in es:
                load[e] += 1
        for e in ex:
            load[e] += h
        return load

    h0_direct = 0
    h0_dev = 0
    min_h0_s0 = None
    min_h0_s1 = None
    for prof in profs:
        ep = [path_edges(eidx, vp) for vp in prof]
        if all(e == frozenset([m + r]) for r, e in enumerate(ep)):
            h0_direct += 1
            continue
        load = make_load(ep, frozenset(), 0)
        best_pair = None
        for r in range(p):
            cr = m + r
            if cr not in ep[r]:
                s0 = sum(w0[e] / load[e] for e in ep[r]) - w0[cr] / (load[cr] + 1)
                s1 = sum(w1[e] / load[e] for e in ep[r]) - w1[cr] / (load[cr] + 1)
                if s0 >= 0 and s1 > 0:
                    if best_pair is None or s1 > best_pair[1]:
                        best_pair = (s0, s1)
        if best_pair is None:
            raise AssertionError(f"h=0 fail {prof}")
        if min_h0_s0 is None or best_pair[0] < min_h0_s0:
            min_h0_s0 = best_pair[0]
        if min_h0_s1 is None or best_pair[1] < min_h0_s1:
            min_h0_s1 = best_pair[1]
        h0_dev += 1

    ext_pass = {h: 0 for h in range(1, H + 1)}
    min_ext_s0 = {h: None for h in range(1, H + 1)}
    min_ext_s1 = {h: None for h in range(1, H + 1)}
    for prof, vex in ext_pairs:
        ep = [path_edges(eidx, vp) for vp in prof]
        ex = path_edges(eidx, vex)
        for h in range(1, H + 1):
            load = make_load(ep, ex, h)
            e0 = h * sum(w0[e] / load[e] for e in ex) - a0
            e1 = h * sum(w1[e] / load[e] for e in ex) - a1
            candidates = []
            if e0 >= 0 and e1 > 0:
                candidates.append((e0, e1))
            if h < H:
                for r in range(p):
                    cr = m + r
                    if cr not in ep[r]:
                        s0 = sum(w0[e] / load[e] for e in ep[r]) - w0[cr] / (load[cr] + 1)
                        s1 = sum(w1[e] / load[e] for e in ep[r]) - w1[cr] / (load[cr] + 1)
                        if s0 >= 0 and s1 > 0:
                            candidates.append((s0, s1))
            if not candidates:
                raise AssertionError(f"h={h} fail {prof} | {vex}")
            chosen = max(candidates, key=lambda pair: pair[1])
            if min_ext_s0[h] is None or chosen[0] < min_ext_s0[h]:
                min_ext_s0[h] = chosen[0]
            if min_ext_s1[h] is None or chosen[1] < min_ext_s1[h]:
                min_ext_s1[h] = chosen[1]
            ext_pass[h] += 1

    return h0_direct, h0_dev, min_h0_s0, min_h0_s1, ext_pass, min_ext_s0, min_ext_s1


def main():
    m = 9
    chords = [(0, 3), (1, 5), (2, 7), (4, 8), (6, 9)]
    H = 3
    p = len(chords)

    edges, eidx, profs, ext_pairs, chord_paths, ext_paths = enumerate_configs(m, chords)
    assert len(edges) == 14
    assert [len(cp) for cp in chord_paths] == [13, 15, 17, 15, 13]
    assert len(ext_paths) == 30
    assert len(profs) == 391
    assert len(ext_pairs) == 786

    # Exact boundary vector (x_0, alpha_0), common denominator D_0 = 4,545,338,014
    w0_exact = [
        Fraction(195760395, 2272669007),
        Fraction(270034704, 2272669007),
        Fraction(319760790, 2272669007),
        Fraction(240604188, 2272669007),
        Fraction(221919200, 2272669007),
        Fraction(229488774, 2272669007),
        Fraction(293216110, 2272669007),
        Fraction(296966900, 2272669007),
        Fraction(204917946, 2272669007),
        Fraction(315145428, 2272669007),
        Fraction(96745677, 649334002),
        Fraction(363902724, 2272669007),
        Fraction(422431657, 2272669007),
        Fraction(397550478, 2272669007),
    ]
    a0_exact = Fraction(1114793237, 4545338014)

    D0 = 1
    for v in w0_exact + [a0_exact]:
        D0 = math.lcm(D0, v.denominator)
    assert D0 == 4545338014

    W0 = sum(w0_exact[m:])
    pos0 = (1 + W0) / (1 - a0_exact)
    assert pos0 == Fraction(8220618327, 3430544777)

    # Exact strict interior rational witness (x_1, alpha_1), common denominator D_1 = 10,000
    D1 = 10000
    floor1_nums = [861, 1188, 1404, 1064, 972, 1015, 1285, 1306, 905]
    chord1_nums = [1382, 1485, 1596, 1854, 1744]
    a1_num = 2448
    assert sum(floor1_nums) == D1
    assert sum(chord1_nums) == 8061

    w1_exact = [Fraction(x, D1) for x in floor1_nums + chord1_nums]
    a1_exact = Fraction(a1_num, D1)

    W1 = sum(w1_exact[m:])
    pos1 = (1 + W1) / (1 - a1_exact)
    assert pos1 == Fraction(18061, 7552)

    h0d, h0v, min_h0_s0, min_h0_s1, extp, min_ext_s0, min_ext_s1 = verify_uniform_exact(
        m, p, H, eidx, profs, ext_pairs, w0_exact, a0_exact, w1_exact, a1_exact
    )

    assert h0d == 1 and h0v == 390
    assert extp == {1: 786, 2: 786, 3: 786}

    print(f"Gadget: m={m}, p={p}, chords={chords}, H={H}, k=6")
    print(f"Simple paths per chord: {[len(cp) for cp in chord_paths]}, external 0->9 paths: {len(ext_paths)}")
    print(f"Configs: {len(profs)} proper chord profiles, {len(ext_pairs)} proper (profile, ext) pairs")
    print(f"Boundary D0 = {D0}")
    print(f"  floor nums = {[int(v * D0) for v in w0_exact[:m]]} (sum={sum(int(v * D0) for v in w0_exact[:m])})")
    print(f"  chord nums = {[int(v * D0) for v in w0_exact[m:]]} (sum={sum(int(v * D0) for v in w0_exact[m:])})")
    print(f"  alpha num  = {int(a0_exact * D0)}")
    print(f"  W0 = {W0} = {float(W0):.12f}")
    print(f"  a0 = {a0_exact} = {float(a0_exact):.12f}")
    print(f"  Boundary limit of lower bounds (1+W0)/(1-a0) = {pos0} = {float(pos0):.15f}")
    print(f"Interior D1 = {D1}")
    print(f"  floor nums = {floor1_nums} (sum={sum(floor1_nums)})")
    print(f"  chord nums = {chord1_nums} (sum={sum(chord1_nums)})")
    print(f"  alpha num  = {a1_num}")
    print(f"  W1 = {W1} = {float(W1):.12f}")
    print(f"  a1 = {a1_exact} = {float(a1_exact):.12f}")
    print(f"  Asymptotic lower bound on PoS at (x1, a1) = {pos1} = {float(pos1):.12f}")

    print("\nSimultaneous zero-float verification (exact Fractions):")
    print(f"  h=0: {h0d} direct + {h0v} non-direct = {h0d + h0v}/{len(profs)} (min_s0={min_h0_s0}, min_s1={min_h0_s1})")
    for h in range(1, H + 1):
        print(f"  h={h}: {extp[h]}/{len(ext_pairs)} (min_s0={min_ext_s0[h]}, min_s1={min_ext_s1[h]})")

    print("\nExact k=6, p=5 chord-confinement check (y_r / (6*alpha) < 5/30 = 1/6):")
    for label, w, a in [("x0", w0_exact, a0_exact), ("x1", w1_exact, a1_exact)]:
        ratios = [w[m + r] / (6 * a) for r in range(p)]
        assert max(ratios) < Fraction(1, 6)
        print(f"  {label}: max={max(ratios)} = {float(max(ratios)):.6f} < 1/6 = {float(Fraction(1, 6)):.6f}")
        for r, rat in enumerate(ratios):
            print(f"    r={r}: {rat} = {float(rat):.6f}")

    print("\nExact finite-depth lower bounds at epsilon=1 (x1, a1, k=6):")
    tm_rec = Fraction(39745444, 17025863)
    bcfm_rec = Fraction(348, 155)
    for t in [1, 2, 3, 4, 5, 6, 8, 10]:
        lb = a1_exact**t + (1 + W1) * ((1 - a1_exact**t) / (1 - a1_exact))
        if t == 3:
            assert lb == Fraction(9262256431, 3906250000)
        if t == 5:
            assert lb == Fraction(3647351899074529, 1525878906250000)
        tags = []
        if lb > bcfm_rec:
            tags.append("> 348/155")
        if lb > Fraction(7, 3):
            tags.append("> 7/3")
        if lb > tm_rec:
            tags.append("> 39745444/17025863")
        if lb > Fraction(239, 100):
            tags.append("> 2.39")
        print(f"  t={t:2d}: PoS >= {float(lb):.12f}  {' '.join(tags)}")

    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
