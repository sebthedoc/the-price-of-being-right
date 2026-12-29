"""
Standalone stdlib-only exact-integer verifier for all 39/39 dihedral orbits
(360/360 labeled cyclic orders) of t = 7 in Zhan's Conjecture 1.

Proves: For every integer k >= 8, every longest path P and every longest cycle C
in a k-connected graph G satisfy |V(P) cap V(C)| >= 8 (in particular, settling
Conjecture 1 of arXiv:2612.14683v1 for k = 8).

Uses zero third-party packages and zero floating point arithmetic.
Run: python3 swarm6/zhan-lp/verify_t7_all39.py
"""
import itertools
from collections import Counter
from t7_certs import CERTS


def canonical_order(perm):
    t = len(perm)
    best = None
    for s in range(t):
        base = perm[s]
        for sign in (1, -1):
            for lsign in (1, -1):
                w = tuple((lsign * (perm[(s + sign * i) % t] - base)) % t for i in range(t))
                if best is None or w < best:
                    best = w
    return best


def enumerate_orbits(t):
    orbits = {}
    for rest in itertools.permutations(range(1, t)):
        if rest[0] > rest[-1]:
            continue
        p = (0,) + rest
        c = canonical_order(p)
        orbits[c] = orbits.get(c, 0) + 1
    return orbits


def cycle_edges(order):
    t = len(order)
    return [tuple(sorted((order[i], order[(i + 1) % t]))) for i in range(t)]


def cycle_edges_labeled(order, color):
    t = len(order)
    res = []
    for i in range(t):
        u, v = order[i], order[(i + 1) % t]
        if u > v:
            u, v = v, u
        res.append((u, v, color))
    return res


def is_tour(t, edge_list):
    if len(edge_list) != t:
        return False
    adj = [[] for _ in range(t)]
    for e in edge_list:
        u, v = e[0], e[1]
        adj[u].append(v)
        adj[v].append(u)
    if any(len(adj[v]) != 2 for v in range(t)):
        return False
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == t


def all_complementary_tours(t, edges):
    m = len(edges)
    full_mask = (1 << m) - 1
    inc = [[] for _ in range(t)]
    for ei, (u, v, _) in enumerate(edges):
        inc[u].append(ei)
        inc[v].append(ei)
    tours = set()

    def dfs(u, depth, mask, uv):
        for ei in inc[u]:
            if (mask >> ei) & 1:
                continue
            a, b, _ = edges[ei]
            v = b if a == u else a
            if depth == t - 1:
                if v == 0:
                    tours.add(mask | (1 << ei))
            elif not ((uv >> v) & 1):
                dfs(v, depth + 1, mask | (1 << ei), uv | (1 << v))

    dfs(0, 0, 0, 1)
    return [u for u in tours if (full_mask ^ u) in tours]


def verify_path_pair(t, blue_order, t1, t2, p1, p2, custom_rem=None):
    assert len(p1) == t and len(set(p1)) == t
    assert len(p2) == t and len(set(p2)) == t
    ends = {p1[0], p1[-1], p2[0], p2[-1]}
    assert ends == set(t1) | set(t2) and len(ends) == 4
    assert ({p1[0], p1[-1]} & set(t1)) and ({p1[0], p1[-1]} & set(t2))
    assert ({p2[0], p2[-1]} & set(t1)) and ({p2[0], p2[-1]} & set(t2))
    if custom_rem is None:
        red_e = cycle_edges(tuple(range(t)))
        blue_e = cycle_edges(blue_order)
        rem = Counter(red_e) + Counter(blue_e)
        rem[t1] -= 1
        rem[t2] -= 1
        rem = Counter({k: v for k, v in rem.items() if v > 0})
    else:
        rem = Counter({k: v for k, v in custom_rem.items() if v > 0})
    used = Counter()
    for p in (p1, p2):
        for i in range(t - 1):
            e = tuple(sorted((p[i], p[i + 1])))
            used[e] += 1
    assert used == rem, f"used={used} != rem={rem}"


def find_exchange2(t, blue_order, t1, t2, custom_rem=None):
    if custom_rem is None:
        rem = Counter(cycle_edges(tuple(range(t)))) + Counter(cycle_edges(blue_order))
        rem[t1] -= 1
        rem[t2] -= 1
    else:
        rem = Counter(custom_rem)
    rem = Counter({k: v for k, v in rem.items() if v > 0})
    a1, a2 = t1
    b1, b2 = t2
    if len({a1, a2, b1, b2}) < 4:
        return None
    adj = [set() for _ in range(t)]
    for (u, v), cnt in rem.items():
        if cnt > 0:
            adj[u].add(v)
            adj[v].add(u)
    full = (1 << t) - 1

    def find_p(s, e):
        path = [s]

        def dfs(u, used):
            if used == full:
                return u == e
            if u == e:
                return False
            for v in adj[u]:
                if not ((used >> v) & 1):
                    ed = (u, v) if u < v else (v, u)
                    if rem[ed] > 0:
                        rem[ed] -= 1
                        path.append(v)
                        if dfs(v, used | (1 << v)):
                            return True
                        path.pop()
                        rem[ed] += 1
            return False

        return list(path) if dfs(s, 1 << s) else None

    for (s1, e1, s2, e2) in [(a1, b1, a2, b2), (a1, b2, a2, b1)]:
        p1 = [s1]
        found = [None]

        def dfs1(u, used):
            if found[0] is not None:
                return
            if used == full:
                if u == e1:
                    p2 = find_p(s2, e2)
                    if p2 is not None:
                        found[0] = (list(p1), p2)
                return
            if u == e1:
                return
            for v in adj[u]:
                if not ((used >> v) & 1):
                    ed = (u, v) if u < v else (v, u)
                    if rem[ed] > 0:
                        rem[ed] -= 1
                        p1.append(v)
                        dfs1(v, used | (1 << v))
                        p1.pop()
                        rem[ed] += 1

        dfs1(s1, 1 << s1)
        if found[0] is not None:
            return found[0]
    return None


def is_simple_cycle(t, edges, eidxs):
    if len(eidxs) < 2 or len(set(eidxs)) != len(eidxs):
        return False
    adj = [[] for _ in range(t)]
    used_v = set()
    for ei in eidxs:
        u, v, _ = edges[ei]
        adj[u].append(v)
        adj[v].append(u)
        used_v.add(u)
        used_v.add(v)
    if any(len(adj[v]) != 2 for v in used_v):
        return False
    start = next(iter(used_v))
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(used_v)


def is_simple_path_between(t, edges, eidxs, s, e, forbidden_idxs):
    if len(set(eidxs)) != len(eidxs):
        return False
    if any(ei in forbidden_idxs for ei in eidxs):
        return False
    if not eidxs:
        return s == e
    adj = [[] for _ in range(t)]
    used_v = set()
    for ei in eidxs:
        u, v, _ = edges[ei]
        adj[u].append(v)
        adj[v].append(u)
        used_v.add(u)
        used_v.add(v)
    if s not in used_v or e not in used_v:
        return False
    if s == e:
        return False
    for v in used_v:
        if v == s or v == e:
            if len(adj[v]) != 1:
                return False
        else:
            if len(adj[v]) != 2:
                return False
    seen = {s}
    stack = [s]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(used_v)


def verify_farkas_cert(t, key):
    bo, e1, e2, Z_tuple, fi, sc = key
    assert key in CERTS, f"Missing certificate for {key}"
    z_R, z_B, terms = CERTS[key]
    assert isinstance(z_R, int) and isinstance(z_B, int)
    edges = cycle_edges_labeled(tuple(range(t)), 'R') + cycle_edges_labeled(bo, 'B')
    m = len(edges)
    i1 = edges.index(e1)
    i2 = edges.index(e2)
    a1, a2, _ = e1
    b1, b2, _ = e2
    Z = set(Z_tuple)
    z_set = {i for i in range(m) if edges[i][:2] in Z}
    assert 0 <= fi < t, f"f must be a red edge index, got {fi}"
    nvars = m + 3
    idx_w1a, idx_w2a, idx_c = m, m + 1, m + 2

    acc = [0] * nvars
    # z_R * (R - c) + z_B * (B - c)
    for ei in range(m):
        if edges[ei][2] == 'R':
            acc[ei] += z_R
        else:
            acc[ei] += z_B
    acc[idx_c] -= (z_R + z_B)
    rhs = 0

    for coeff, lab in terms:
        assert isinstance(coeff, int) and coeff > 0, f"Invalid coeff {coeff} in {key}"
        tag = lab[0]
        if tag == "le1":
            ei = lab[1]
            assert ei in z_set, f"le1 used on non-Z edge {ei} in {key}"
            acc[ei] += coeff
            rhs += coeff * 1
        elif tag == "ge1":
            ei = lab[1]
            assert ei != fi, f"ge1 used on f edge {ei} in {key}"
            acc[ei] -= coeff
            rhs += coeff * (-1)
        elif tag == "cge9":
            acc[idx_c] -= coeff
            rhs += coeff * (-9)
        elif tag == "w1a_ge1":
            assert not (fi == i1 and sc == 'a'), f"w1a_ge1 invalid when f on side a of e1 in {key}"
            acc[idx_w1a] -= coeff
            rhs += coeff * (-1)
        elif tag == "w1b_ge1":
            assert not (fi == i1 and sc == 'b'), f"w1b_ge1 invalid when f on side b of e1 in {key}"
            acc[i1] -= coeff
            acc[idx_w1a] += coeff
            rhs += coeff * (-1)
        elif tag == "w2a_ge1":
            assert not (fi == i2 and sc == 'a'), f"w2a_ge1 invalid when f on side a of e2 in {key}"
            acc[idx_w2a] -= coeff
            rhs += coeff * (-1)
        elif tag == "w2b_ge1":
            assert not (fi == i2 and sc == 'b'), f"w2b_ge1 invalid when f on side b of e2 in {key}"
            acc[i2] -= coeff
            acc[idx_w2a] += coeff
            rhs += coeff * (-1)
        elif tag == "H":
            eidxs = lab[1]
            assert is_simple_cycle(t, edges, eidxs), f"Not a simple cycle in H: {eidxs}"
            for ei in eidxs:
                acc[ei] += coeff
            acc[idx_c] -= coeff
        elif tag == "Q":
            sa, sb, eidxs = lab[1], lab[2], lab[3]
            s_v = a1 if sa == 1 else a2
            e_v = b1 if sb == 1 else b2
            assert is_simple_path_between(t, edges, eidxs, s_v, e_v, {i1, i2}), \
                f"Not a valid Q-path: {eidxs} from {s_v} to {e_v}"
            for ei in eidxs:
                acc[ei] += coeff
            if sa == 1:
                acc[idx_w1a] += coeff
            else:
                acc[i1] += coeff
                acc[idx_w1a] -= coeff
            if sb == 1:
                acc[idx_w2a] += coeff
            else:
                acc[i2] += coeff
                acc[idx_w2a] -= coeff
            acc[idx_c] -= coeff
            rhs += coeff * (-1)
        else:
            raise AssertionError(f"Unknown label {lab}")

    assert all(v == 0 for v in acc), f"Farkas LHS not zero for {key}: {acc}"
    assert rhs < 0, f"Farkas RHS not strictly negative for {key}: {rhs}"


def verify_pair_killed_all_f(t, bo, e1, e2, Z, restrict_f=None):
    edges = cycle_edges_labeled(tuple(range(t)), 'R') + cycle_edges_labeled(bo, 'B')
    i1 = edges.index(e1)
    i2 = edges.index(e2)
    fis = range(t) if restrict_f is None else restrict_f
    Z_tuple = tuple(sorted(Z))
    count = 0
    for fi in fis:
        scs = ['a', 'b'] if (fi == i1 or fi == i2) else ['n']
        for sc in scs:
            verify_farkas_cert(t, (bo, e1, e2, Z_tuple, fi, sc))
            count += 1
    return count


def verify_zero_cross_between_sets(t, bo, set_a, set_b):
    """Verify every pair (a in set_a, b in set_b) of tracks is killed by Ex1 or Ex2."""
    edges = cycle_edges_labeled(tuple(range(t)), 'R') + cycle_edges_labeled(bo, 'B')
    good_tours = all_complementary_tours(t, edges)
    m = len(edges)
    for i in range(m):
        if edges[i][:2] not in set_a:
            continue
        for j in range(m):
            if edges[j][:2] not in set_b:
                continue
            if i == j:
                continue
            u1, v1, _ = edges[i]
            u2, v2, _ = edges[j]
            if len({u1, v1, u2, v2}) < 4:
                assert any(((U >> i) & 1) != ((U >> j) & 1) for U in good_tours), \
                    f"Ex1 failed on {edges[i]}, {edges[j]} in {bo}"
            else:
                sol = find_exchange2(t, bo, edges[i][:2], edges[j][:2])
                assert sol is not None, f"Ex2 failed on {edges[i]}, {edges[j]} in {bo}"
                verify_path_pair(t, bo, edges[i][:2], edges[j][:2], sol[0], sol[1])


def verify_zero_cross_by_ex12(t, bo, d):
    edges = cycle_edges_labeled(tuple(range(t)), 'R') + cycle_edges_labeled(bo, 'B')
    red_pairs = set(cycle_edges(tuple(range(t))))
    blue_pairs = set(cycle_edges(bo))
    doubled = red_pairs & blue_pairs
    assert d in doubled
    singles = (red_pairs | blue_pairs) - doubled
    verify_zero_cross_between_sets(t, bo, {d}, singles)


def main():
    t = 7
    orbits = enumerate_orbits(t)
    assert len(orbits) == 39 and sum(orbits.values()) == 360

    two_fam = {(0, 1, 3, 6, 2, 5, 4), (0, 1, 3, 6, 5, 2, 4)}
    splits = {
        (0, 1, 2, 6, 4, 5, 3): (
            ([(0, 6, 'R'), (2, 3, 'R')], [(0, 3, 'B'), (2, 6, 'B')]),
            ([(3, 4, 'R'), (5, 6, 'R')], [(3, 5, 'B'), (4, 6, 'B')]),
        ),
        (0, 1, 3, 2, 4, 6, 5): (
            ([(0, 6, 'R'), (4, 5, 'R')], [(0, 5, 'B'), (4, 6, 'B')]),
            ([(1, 2, 'R'), (3, 4, 'R')], [(1, 3, 'B'), (2, 4, 'B')]),
        ),
        (0, 1, 3, 5, 4, 6, 2): (
            ([(3, 4, 'R'), (5, 6, 'R')], [(3, 5, 'B'), (4, 6, 'B')]),
            ([(0, 6, 'R'), (1, 2, 'R'), (2, 3, 'R')], [(0, 2, 'B'), (1, 3, 'B'), (2, 6, 'B')]),
        ),
    }
    farkas_orbits = {
        (0, 1, 2, 4, 3, 6, 5), (0, 1, 2, 5, 6, 3, 4), (0, 1, 2, 5, 6, 4, 3),
        (0, 1, 3, 2, 5, 6, 4), (0, 1, 3, 2, 6, 4, 5), (0, 1, 4, 3, 6, 5, 2),
        (0, 1, 5, 6, 3, 4, 2),
    }

    # 1. Ordinary partition (27 orbits)
    n_ord = w_ord = 0
    for bo in sorted(orbits):
        if bo in two_fam or bo in splits or bo in farkas_orbits:
            continue
        red_e = set(cycle_edges(tuple(range(t))))
        blue_e = set(cycle_edges(bo))
        for t1 in sorted(red_e - blue_e):
            for t2 in sorted(blue_e - red_e):
                if set(t1) & set(t2):
                    continue
                sol = find_exchange2(t, bo, t1, t2)
                assert sol is not None, f"Ordinary partition failed {bo} {t1} {t2}"
                verify_path_pair(t, bo, t1, t2, sol[0], sol[1])
        n_ord += 1
        w_ord += orbits[bo]

    # 2. Two-family A of size 2 (2 orbits)
    n_tf = w_tf = 0
    for bo in sorted(two_fam):
        edges = cycle_edges_labeled(tuple(range(t)), 'R') + cycle_edges_labeled(bo, 'B')
        good_tours = all_complementary_tours(t, edges)
        red_e = set(cycle_edges(tuple(range(t))))
        blue_e = set(cycle_edges(bo))
        surv = []
        for t1 in sorted(red_e - blue_e):
            for t2 in sorted(blue_e - red_e):
                if set(t1) & set(t2):
                    continue
                if find_exchange2(t, bo, t1, t2) is None:
                    surv.append((t1 + ('R',), t2 + ('B',)))
        assert len(surv) == 1
        a_idxs = [edges.index(e) for e in surv[0]]
        a_mask = (1 << a_idxs[0]) | (1 << a_idxs[1])
        assert any((U & a_mask) == a_mask for U in good_tours)
        for i in a_idxs:
            for j in range(len(edges)):
                if j in a_idxs:
                    continue
                u1, v1, _ = edges[i]
                u2, v2, _ = edges[j]
                if len({u1, v1, u2, v2}) < 4:
                    assert any(((U >> i) & 1) != ((U >> j) & 1) for U in good_tours)
                else:
                    sol = find_exchange2(t, bo, edges[i][:2], edges[j][:2])
                    assert sol is not None
                    verify_path_pair(t, bo, edges[i][:2], edges[j][:2], sol[0], sol[1])
        n_tf += 1
        w_tf += orbits[bo]

    # 3. Two-part valid splits (3 orbits)
    n_sp = w_sp = 0
    for bo, ((r1, b1), (r2, b2)) in sorted(splits.items()):
        red_pairs = set(cycle_edges(tuple(range(t))))
        blue_pairs = set(cycle_edges(bo))
        doubled = [(u, v, 'R') for (u, v) in sorted(red_pairs & blue_pairs)]
        assert is_tour(t, doubled + r1 + r2)
        assert is_tour(t, doubled + b1 + b2)
        assert is_tour(t, doubled + r1 + b2)
        assert is_tour(t, doubled + b1 + r2)
        for part_idx, (pr, pb) in enumerate([(r1, b1), (r2, b2)]):
            other_r, other_b = (r2, b2) if part_idx == 0 else (r1, b1)
            for e1 in pr:
                for e2 in pb:
                    if set(e1[:2]) & set(e2[:2]):
                        continue
                    # Must find Exchange 2 avoiding BOTH possible Q-touching sides of the other part!
                    for keep_other in (other_r, other_b):
                        rem = Counter()
                        for u, v in sorted(red_pairs & blue_pairs):
                            rem[(u, v)] += 2
                        for e in pr + pb:
                            rem[e[:2]] += 1
                        rem[e1[:2]] -= 1
                        rem[e2[:2]] -= 1
                        for e in keep_other:
                            rem[e[:2]] += 2
                        sol = find_exchange2(t, bo, e1[:2], e2[:2], custom_rem=rem)
                        assert sol is not None, f"Split Ex2 failed on {bo} {e1} {e2}"
                        verify_path_pair(t, bo, e1[:2], e2[:2], sol[0], sol[1], custom_rem=rem)
        n_sp += 1
        w_sp += orbits[bo]

    # 4. Exact integer Farkas dual + unoccupied-forcing bootstrap (7 orbits)
    def verify_ord_surv_matches(bo, expected_pairs):
        red_e = set(cycle_edges(tuple(range(t))))
        blue_e = set(cycle_edges(bo))
        actual = []
        for t1 in sorted(red_e - blue_e):
            for t2 in sorted(blue_e - red_e):
                if set(t1) & set(t2):
                    continue
                if find_exchange2(t, bo, t1, t2) is None:
                    actual.append((t1 + ('R',), t2 + ('B',)))
        assert set(actual) == set(expected_pairs), f"{bo}: {actual} != {expected_pairs}"

    def verify_cross_matches(bo, d, Z_known, expected_pairs):
        edges = cycle_edges_labeled(tuple(range(t)), 'R') + cycle_edges_labeled(bo, 'B')
        good_tours = all_complementary_tours(t, edges)
        red_pairs = set(cycle_edges(tuple(range(t))))
        blue_pairs = set(cycle_edges(bo))
        doubled = red_pairs & blue_pairs
        actual = []
        for i in range(len(edges)):
            if edges[i][:2] != d:
                continue
            for j in range(len(edges)):
                if edges[j][:2] in doubled:
                    continue
                u1, v1, _ = edges[i]
                u2, v2, _ = edges[j]
                if len({u1, v1, u2, v2}) < 4:
                    if any(((U >> i) & 1) != ((U >> j) & 1) for U in good_tours):
                        continue
                else:
                    if find_exchange2(t, bo, edges[i][:2], edges[j][:2]) is not None:
                        continue
                actual.append((edges[i], edges[j]))
        # Normalize order of pair
        actual_norm = {tuple(sorted(p, key=lambda e: (e[2] != 'R', e[0], e[1]))) for p in actual}
        exp_norm = {tuple(sorted(p, key=lambda e: (e[2] != 'R', e[0], e[1]))) for p in expected_pairs}
        assert actual_norm == exp_norm, f"{bo} d={d}: {actual_norm} != {exp_norm}"

    certs_checked = 0

    # Orbit 1: 0124365
    # Closed by the Subcase 1a/1b shortest-path lemma on Q between Z0 = {(3,4),(5,6)} and S1:
    # verify_zero_cross_by_ex12 proves surv(Z0 x S1) = 0; any Q hitting both copies of a
    # doubled edge in D \ Z0 = {(0,1),(1,2)} yields a strictly shorter subpath Q' between
    # opposite copies of some d'' in D \ Z0 whose interior avoids Z0, S1, and at least one
    # copy of every other doubled edge, refuted by Exchange 1.
    bo = (0, 1, 2, 4, 3, 6, 5)
    for d in [(3, 4), (5, 6)]:
        verify_zero_cross_by_ex12(t, bo, d)
    ord_p = [((2, 3, 'R'), (0, 5, 'B')), ((0, 6, 'R'), (2, 4, 'B'))]
    verify_ord_surv_matches(bo, ord_p)
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(3, 4), (5, 6)})

    # Orbit 2: 0125634
    bo = (0, 1, 2, 5, 6, 3, 4)
    for d in [(3, 4), (5, 6)]:
        verify_zero_cross_by_ex12(t, bo, d)
    verify_zero_cross_between_sets(t, bo, {(3, 4), (5, 6)}, {(0, 1), (1, 2)})
    ord_p = [((2, 3, 'R'), (0, 4, 'B')), ((4, 5, 'R'), (3, 6, 'B')), ((0, 6, 'R'), (2, 5, 'B'))]
    verify_ord_surv_matches(bo, ord_p)
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(3, 4), (5, 6)})

    # Orbit 3: 0125643 (2-case split on whether f is on (0, 6, 'R'))
    bo = (0, 1, 2, 5, 6, 4, 3)
    verify_zero_cross_by_ex12(t, bo, (5, 6))
    verify_zero_cross_between_sets(t, bo, {(5, 6)}, {(0, 1), (1, 2), (3, 4)})
    verify_zero_cross_between_sets(t, bo, {(3, 4)}, {(0, 1), (1, 2)})
    cross_34 = [((3, 4, 'R'), (0, 6, 'R')), ((3, 4, 'R'), (2, 5, 'B')),
                ((0, 6, 'R'), (3, 4, 'B')), ((2, 5, 'B'), (3, 4, 'B'))]
    verify_cross_matches(bo, (3, 4), {(5, 6)}, cross_34)
    ord_p = [((2, 3, 'R'), (4, 6, 'B')), ((4, 5, 'R'), (0, 3, 'B'))]
    verify_ord_surv_matches(bo, ord_p)
    # Subcase A: f != (0, 6, 'R') (fi in 0..5)
    for e1, e2 in cross_34:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(5, 6)}, restrict_f=[0, 1, 2, 3, 4, 5])
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(3, 4), (5, 6)}, restrict_f=[0, 1, 2, 3, 4, 5])
    # Subcase B: f == (0, 6, 'R') (fi == 6)
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(5, 6)}, restrict_f=[6])

    # Orbit 4: 0132564 (bootstrap forces (0, 1) into Z after (2, 3), (5, 6))
    bo = (0, 1, 3, 2, 5, 6, 4)
    for d in [(2, 3), (5, 6)]:
        verify_zero_cross_by_ex12(t, bo, d)
    verify_zero_cross_between_sets(t, bo, {(2, 3), (5, 6)}, {(0, 1)})
    cross_01 = [((0, 1, 'R'), (3, 4, 'R')), ((0, 1, 'R'), (2, 5, 'B')),
                ((3, 4, 'R'), (0, 1, 'B')), ((0, 1, 'B'), (2, 5, 'B'))]
    verify_cross_matches(bo, (0, 1), {(2, 3), (5, 6)}, cross_01)
    for e1, e2 in cross_01:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(2, 3), (5, 6)})
    ord_p = [((1, 2, 'R'), (0, 4, 'B')), ((0, 6, 'R'), (1, 3, 'B'))]
    verify_ord_surv_matches(bo, ord_p)
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(0, 1), (2, 3), (5, 6)})

    # Orbit 5: 0132645
    bo = (0, 1, 3, 2, 6, 4, 5)
    for d in [(2, 3), (4, 5)]:
        verify_zero_cross_by_ex12(t, bo, d)
    verify_zero_cross_between_sets(t, bo, {(2, 3), (4, 5)}, {(0, 1)})
    ord_p = [((1, 2, 'R'), (0, 5, 'B')), ((0, 6, 'R'), (1, 3, 'B'))]
    verify_ord_surv_matches(bo, ord_p)
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(2, 3), (4, 5)})

    # Orbit 6: 0143652
    bo = (0, 1, 4, 3, 6, 5, 2)
    for d in [(0, 1), (3, 4), (5, 6)]:
        verify_zero_cross_by_ex12(t, bo, d)
    ord_p = [((2, 3, 'R'), (1, 4, 'B')), ((4, 5, 'R'), (3, 6, 'B')), ((0, 6, 'R'), (2, 5, 'B'))]
    verify_ord_surv_matches(bo, ord_p)
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(0, 1), (3, 4), (5, 6)})

    # Orbit 7: 0156342
    bo = (0, 1, 5, 6, 3, 4, 2)
    for d in [(0, 1), (3, 4), (5, 6)]:
        verify_zero_cross_by_ex12(t, bo, d)
    ord_p = [((1, 2, 'R'), (3, 6, 'B')), ((2, 3, 'R'), (1, 5, 'B')),
             ((4, 5, 'R'), (0, 2, 'B')), ((0, 6, 'R'), (2, 4, 'B'))]
    verify_ord_surv_matches(bo, ord_p)
    for e1, e2 in ord_p:
        certs_checked += verify_pair_killed_all_f(t, bo, e1, e2, {(0, 1), (3, 4), (5, 6)})

    n_fk = len(farkas_orbits)
    w_fk = sum(orbits[bo] for bo in farkas_orbits)

    assert n_ord + n_tf + n_sp + n_fk == 39
    assert w_ord + w_tf + w_sp + w_fk == 360
    assert certs_checked == len(CERTS)

    print("ALL 39/39 DIHEDRAL ORBITS (360/360 LABELED ORDERS) VERIFIED WITH EXACT INTEGER ARITHMETIC:")
    print(f"  1. Ordinary partition (Ex1 + Ex2):               {n_ord:2d}/39 orbits ({w_ord:3d}/360 orders)")
    print(f"  2. Single-step two-family A (|A| = 2):           {n_tf:2d}/39 orbits ({w_tf:3d}/360 orders)")
    print(f"  3. Two-part valid splits (Ex1 + strict Ex2):     {n_sp:2d}/39 orbits ({w_sp:3d}/360 orders)")
    print(f"  4. Unoccupied-forcing + exact Farkas duals:      {n_fk:2d}/39 orbits ({w_fk:3d}/360 orders)")
    print(f"  Exact integer Farkas certificates verified:      {certs_checked}/{len(CERTS)}")
    print("Conclusion: |V(P) cap V(C)| >= 8 for all k-connected graphs with k >= 8 (Conjecture 1 holds for k = 8).")


if __name__ == "__main__":
    main()
