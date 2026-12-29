import math
from fractions import Fraction
import sys

import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_exact import enumerate_configs, path_edges
from lp_solver import solve_cutting_plane

m, chords = 9, [(0,3),(1,5),(2,7),(4,8),(6,9)]
H = 3
p = len(chords)
E = m + p
edges, eidx, profs, ext_pairs = enumerate_configs(m, chords)

# Exact LP-optimal boundary vector x0 for m=9, p=5, chords=(0,3),(1,5),(2,7),(4,8),(6,9), H=3
# Verified by exact rational RREF on 15 linearly independent tight constraints.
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

assert all(v > 0 for v in w0_exact)
assert 0 < a0_exact < 1
assert sum(w0_exact[:m]) == 1

D0 = 1
for v in w0_exact + [a0_exact]:
    D0 = math.lcm(D0, v.denominator)
print(f"Gadget: m={m}, p={p}, chords={chords}, H={H}")
print(f"Configs: {len(profs)} proper chord profiles, {len(ext_pairs)} proper (profile, ext) pairs")
print(f"Boundary common denominator D0 = {D0}")
print("w0 floor nums:", [int(v * D0) for v in w0_exact[:m]], "sum=", sum(int(v * D0) for v in w0_exact[:m]))
print("w0 chord nums:", [int(v * D0) for v in w0_exact[m:]], "sum=", sum(int(v * D0) for v in w0_exact[m:]))
print("a0 num:", int(a0_exact * D0))

W0 = sum(w0_exact[m:])
pos0 = (1 + W0) / (1 - a0_exact)
print(f"W0 = {W0} = {float(W0):.12f}")
print(f"a0 = {a0_exact} = {float(a0_exact):.12f}")
print(f"Boundary asymptotic PoS = {pos0} = {float(pos0):.15f}")

# Check chord_confined_step inequality at x0 for k=6: y_r / (6 * a0) < 5/24 <=> 4 * y_r < 5 * a0
for r in range(p):
    assert 4 * w0_exact[m + r] < 5 * a0_exact, f"chord {r} fails k=6 bound"
print(f"Boundary k=6 chord_confined: max y_r/(6*a0) = {max(float(w0_exact[m+r]/(6*a0_exact)) for r in range(p)):.6f} < 5/24 = {5/24:.6f}")

def find_interior_direction(w0, a0):
    def make_load(ep, ex, h):
        load = [1 if e < m else 0 for e in range(E)]
        for es in ep:
            for e in es: load[e] += 1
        for e in ex: load[e] += h
        return load
    tight_rows = []
    for prof in profs:
        ep = [path_edges(eidx, vp) for vp in prof]
        if all(e == frozenset([m + r]) for r, e in enumerate(ep)):
            continue
        load = make_load(ep, frozenset(), 0)
        has_pos = False
        opts = []
        for r in range(p):
            cr = m + r
            if cr not in ep[r]:
                sl = sum(w0[e] / load[e] for e in ep[r]) - w0[cr] / (load[cr] + 1)
                if sl > 0:
                    has_pos = True
                    break
                if sl == 0:
                    row = [0.0] * (E + 1)
                    for e in ep[r]: row[e] += 1.0 / load[e]
                    row[cr] -= 1.0 / (load[cr] + 1)
                    opts.append(row)
        if not has_pos and opts:
            tight_rows.append(opts[0])
    for prof, vex in ext_pairs:
        ep = [path_edges(eidx, vp) for vp in prof]
        ex = path_edges(eidx, vex)
        for h in range(1, H + 1):
            load = make_load(ep, ex, h)
            ext_sl = h * sum(w0[e] / load[e] for e in ex) - a0
            if ext_sl > 0:
                continue
            opts = []
            if ext_sl == 0:
                row = [0.0] * (E + 1)
                for e in ex: row[e] += float(h) / load[e]
                row[E] = -1.0
                opts.append(row)
            has_pos = False
            if h < H:
                for r in range(p):
                    cr = m + r
                    if cr not in ep[r]:
                        sl = sum(w0[e] / load[e] for e in ep[r]) - w0[cr] / (load[cr] + 1)
                        if sl > 0:
                            has_pos = True
                            break
                        if sl == 0:
                            row = [0.0] * (E + 1)
                            for e in ep[r]: row[e] += 1.0 / load[e]
                            row[cr] -= 1.0 / (load[cr] + 1)
                            opts.append(row)
            if not has_pos and opts:
                tight_rows.append(opts[0])
    print(f"Truly tight (zero max-slack) constraints at x0: {len(tight_rows)}")
    nv = E + 2
    c = [0.0] * (E + 1) + [1.0]
    A = [
        [1.0]*m + [0.0]*(p+2),
        [-1.0]*m + [0.0]*(p+2),
    ]
    b = [float(m), -float(m)]
    for j in range(E + 1):
        row = [0.0] * nv
        row[j] = 1.0
        A.append(row)
        b.append(2.0)
    for r in tight_rows:
        row = [-val for val in r] + [1.0]
        A.append(row)
        b.append(-sum(r))
    st, obj, sol = solve_cutting_plane(c, A, b, max_cuts=100)
    assert st == 'optimal' and obj > 1e-4, f"no interior dir: {st}, {obj}"
    d = [sol[j] - 1.0 for j in range(E + 1)]
    print(f"Interior direction found, min tight-row gain = {obj:.6f}")
    return d

def verify_uniform_exact(w0, a0, w1, a1):
    """ZERO-FLOAT exact Fraction simultaneous witness check."""
    assert len(w0) == E and len(w1) == E
    assert all(isinstance(v, Fraction) and v > 0 for v in w0 + [a0])
    assert all(isinstance(v, Fraction) and v > 0 for v in w1 + [a1])
    assert sum(w0[:m]) == 1 and sum(w1[:m]) == 1
    assert a0 < 1 and a1 < 1
    assert all(4 * w0[m + r] < 5 * a0 for r in range(p))
    assert all(4 * w1[m + r] < 5 * a1 for r in range(p))

    def make_load(ep, ex, h):
        load = [1 if e < m else 0 for e in range(E)]
        for es in ep:
            for e in es: load[e] += 1
        for e in ex: load[e] += h
        return load

    h0_direct = 0
    h0_dev = 0
    for prof in profs:
        ep = [path_edges(eidx, vp) for vp in prof]
        if all(e == frozenset([m + r]) for r, e in enumerate(ep)):
            h0_direct += 1
            continue
        load = make_load(ep, frozenset(), 0)
        ok = False
        for r in range(p):
            cr = m + r
            if cr not in ep[r]:
                s0 = sum(w0[e] / load[e] for e in ep[r]) - w0[cr] / (load[cr] + 1)
                s1 = sum(w1[e] / load[e] for e in ep[r]) - w1[cr] / (load[cr] + 1)
                if s0 >= 0 and s1 > 0:
                    ok = True
                    break
        if not ok:
            return False, f"h=0 fail {prof}"
        h0_dev += 1

    ext_pass = {h: 0 for h in range(1, H + 1)}
    for prof, vex in ext_pairs:
        ep = [path_edges(eidx, vp) for vp in prof]
        ex = path_edges(eidx, vex)
        for h in range(1, H + 1):
            load = make_load(ep, ex, h)
            e0 = h * sum(w0[e] / load[e] for e in ex) - a0
            e1 = h * sum(w1[e] / load[e] for e in ex) - a1
            ok = (e0 >= 0 and e1 > 0)
            if not ok and h < H:
                for r in range(p):
                    cr = m + r
                    if cr not in ep[r]:
                        s0 = sum(w0[e] / load[e] for e in ep[r]) - w0[cr] / (load[cr] + 1)
                        s1 = sum(w1[e] / load[e] for e in ep[r]) - w1[cr] / (load[cr] + 1)
                        if s0 >= 0 and s1 > 0:
                            ok = True
                            break
            if not ok:
                return False, f"h={h} fail {prof} | {vex}"
            ext_pass[h] += 1
    return True, (h0_direct, h0_dev, ext_pass)

d = find_interior_direction(w0_exact, a0_exact)

best_w1 = None
for D1 in [10000, 20000, 50000, 100000]:
    for eps in [0.0005, 0.001, 0.002, 0.003, 0.005, 0.008, 0.01]:
        nums = [round((float(w0_exact[j]) + eps * d[j]) * D1) for j in range(E)]
        nums[0] += D1 - sum(nums[:m])
        a1_num = round((float(a0_exact) + eps * d[E]) * D1)
        if any(x <= 0 for x in nums) or a1_num <= 0 or a1_num >= D1:
            continue
        w1 = [Fraction(x, D1) for x in nums]
        a1 = Fraction(a1_num, D1)
        ok, info = verify_uniform_exact(w0_exact, a0_exact, w1, a1)
        if ok:
            pos1 = (1 + sum(w1[m:])) / (1 - a1)
            if best_w1 is None or pos1 > best_w1[0]:
                best_w1 = (pos1, D1, eps, nums, a1_num, w1, a1, info)
    if best_w1 is not None and best_w1[0] > Fraction(2395, 1000):
        break

assert best_w1 is not None, "failed to find strict interior witness!"
pos1, D1, eps, nums, a1_num, w1, a1, (h0d, h0v, extp) = best_w1
print(f"\n=== STRICT INTERIOR RATIONAL WITNESS x1 (D1={D1}, eps={eps}) ===")
print(f"h=0 verified: {h0d} direct + {h0v} non-direct = {h0d + h0v}/{len(profs)}")
print(f"h=1..{H} verified: {extp} (each / {len(ext_pairs)})")
print(f"floor nums = {nums[:m]} (sum={sum(nums[:m])})")
print(f"chord nums = {nums[m:]} (sum={sum(nums[m:])})")
print(f"alpha num  = {a1_num}")
print(f"W1 = {sum(w1[m:])} = {float(sum(w1[m:])):.12f}")
print(f"a1 = {a1} = {float(a1):.12f}")
print(f"Asymptotic PoS(x1) = {pos1} = {float(pos1):.12f}")
print(f"k=6 chord_confined: max y_r/(6*a1) = {max(float(w1[m+r]/(6*a1)) for r in range(p)):.6f} < 5/24 = {5/24:.6f}")

# Check exact finite-depth lower bounds at epsilon = 1 (x1, a1, k = 6)
print("\n=== EXACT FINITE-DEPTH LOWER BOUNDS AT epsilon=1 (x1, a1, k=6) ===")
W1 = sum(w1[m:])
prev_rec = Fraction(9005268423, 3817609580)
tm_rec = Fraction(39745444, 17025863)
bcfm_rec = Fraction(348, 155)
for t in [1, 2, 3, 4, 5, 6, 8, 10]:
    lb = a1**t + (1 + W1) * ((1 - a1**t) / (1 - a1))
    tags = []
    if lb > bcfm_rec: tags.append("> 348/155")
    if lb > Fraction(7, 3): tags.append("> 7/3")
    if lb > tm_rec: tags.append("> 39745444/17025863")
    if lb > prev_rec: tags.append("> 2.358876")
    if lb > Fraction(239, 100): tags.append("> 2.39")
    print(f"  t={t:2d}: PoS >= {float(lb):.12f}  {' '.join(tags)}")
