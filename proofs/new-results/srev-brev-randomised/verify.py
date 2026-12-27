#!/usr/bin/env python3
"""Rigorous (ball-arithmetic) lower bound on REV / max{SREV,BREV} for a certificate JSON.

usage: python verify.py certificate.json        (needs python-flint)

Limit instance (N -> infinity, see RESULT.md):
  * group j: N iid items, P[X >= v] = lam_j/(N v) for v in {lo_j/H,...,hi_j/H}
  * a block of many tiny items whose total value concentrates at c
Mechanism: the block is sold as a bundle at price c; on the rest a menu:
  tier k = (theta_k, F_k): pay fee F_k; every "cheap" item can be bought at its
  price lo_j; every "exp" item can be bought as a lottery (prob. theta_k, price theta_k*lo_j).
  The buyer takes the best tier, or nothing.
All probabilities are compound Poisson; values are integers in units 1/H.
"""
import json, sys
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
ctx.prec = 140

def A(x):  # exact rational -> ball
    return arb(fmpq(x.numerator, x.denominator))

def panjer(rates, N):
    """pmf on 0..N-1 of sum_{k>=1} k*Pois(rates[k])."""
    nz = sorted((k, k * A(r)) for k, r in rates.items() if k >= 1 and r > 0)
    tot = sum((r for k, r in rates.items() if k >= 1), Fr(0))
    p = [(-A(tot)).exp()] + [arb(0)] * (N - 1)
    for n in range(1, N):
        s = arb(0)
        for k, w in nz:
            if k > n: break
            s += w * p[n - k]
        p[n] = s / n
    return p

def tails(p):  # tail[n] = P(X >= n), n = 0..len(p)
    t = [arb(1)]
    for x in p: t.append(t[-1] - x)
    return t

def main(path):
    d = json.load(open(path))
    H = d["H"]; c = Fr(d["c"])
    cheap = [(Fr(l), lo, hi) for l, lo, hi in d["cheap"]]
    exp = [(Fr(l), lo, hi) for l, lo, hi in d["exp"]]
    tiers = [(Fr(t), Fr(F)) for t, F in d["tiers"]]
    assert all(0 <= t <= 1 and F >= 0 for t, F in tiers)
    assert all(l > 0 and 1 <= lo <= hi for l, lo, hi in cheap + exp) and c > 0

    total = {}; sc = {}; se = {}; wc = {}; we = {}
    add = lambda D, k, x: D.__setitem__(k, D.get(k, Fr(0)) + x)
    for groups, surplus, paid in ((cheap, sc, wc), (exp, se, we)):
        for lam, lo, hi in groups:
            for k in range(lo, hi + 1):
                # Poisson intensity of the atom at value k/H
                m = lam * H / k - (lam * H / (k + 1) if k < hi else 0)
                add(total, k, m); add(surplus, k - lo, m); add(paid, k - lo, m * Fr(lo, H))

    # ---- SREV and BREV ------------------------------------------------------
    srev = sum((l for l, _, _ in cheap + exp), Fr(0))
    T = 40 * H
    tz = tails(panjer(total, T + 1))
    brev = A(c)                                  # prices p <= c
    for n in range(0, T + 1):                    # prices p = c + n/H
        brev = brev.max(A(c + Fr(n, H)) * tz[n])
    # prices above c+40: Chernoff, (c+t) exp(-t/2 + sum m (e^{v/2}-1)) is decreasing for t>=40
    mgf = sum((A(m) * (A(Fr(k, 2 * H)).exp() - 1) for k, m in total.items()), arb(0))
    far = A(c + 40) * (mgf - 20).exp()
    brev = brev.max(far)
    M = A(srev).max(brev).max(A(c))

    # ---- revenue of the menu -------------------------------------------------
    NE = 30 * H                                  # truncation only drops revenue >= 0
    pe = panjer(se, NE)
    # zero-surplus exp atoms do not move E; panjer() ignores them
    NC = 8 * H
    Qc = tails(panjer(sc, NC))
    maxs = max(max(sc), max(se))
    tier_of = []; need = []
    for e in range(NE + maxs + 1):
        val = [th * Fr(e, H) - F for th, F in tiers]
        j = max(range(len(tiers)), key=lambda i: val[i])   # any maximiser is allowed
        G = val[j]
        q = -G * H
        t = 0 if q <= 0 else -((-q.numerator) // q.denominator)     # ceil
        assert t <= NC
        tier_of.append(j); need.append(t)
    R = arb(0)
    # entry fees
    for e in range(NE):
        R += pe[e] * A(tiers[tier_of[e]][1]) * Qc[need[e]]
    # cheap purchases (Mecke/Campbell formula)
    for s, w in wc.items():
        acc = arb(0)
        for e in range(NE):
            acc += pe[e] * Qc[max(need[e] - s, 0)]
        R += A(w) * acc
    # exp purchases
    thQ = [A(tiers[tier_of[e]][0]) * Qc[need[e]] for e in range(NE + maxs + 1)]
    for s, w in we.items():
        acc = arb(0)
        for e in range(NE):
            acc += pe[e] * thQ[e + s]
        R += A(w) * acc

    ratio = (A(c) + R) / M
    print("SREV      =", A(srev).str(15))
    print("BREV      =", brev.str(15), " (far-price bound", far.str(5), ")")
    print("menu rev  =", R.str(15))
    print("block rev =", A(c).str(15))
    print("ratio     =", ratio.str(15))
    print("certified: ratio >", float(ratio.lower()))

if __name__ == "__main__":
    main(sys.argv[1])
