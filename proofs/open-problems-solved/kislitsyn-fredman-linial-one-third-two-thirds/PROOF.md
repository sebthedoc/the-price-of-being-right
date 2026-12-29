# Kislitsyn-Fredman-Linial 1/3-2/3 Conjecture: Literature Check and Exponentially Improved Small-Range Bound

Date: 2026-12-29
Target: kislitsyn-fredman-linial-one-third-two-thirds (Kislitsyn 1968, Fredman 1975/1976, Linial 1984)

## 1. Status Check Through 29 December 2026

Live arXiv API queries (`all:"balance constant" AND all:poset`, `(all:Kislitsyn OR all:Fredman OR all:"one-third") AND all:poset`) and catalog searches across arXiv, hexagonmath.org, and Zenodo show a split status as of 29 December 2026: on peer-reviewed journals and arXiv alone, arXiv:2609.30888v2 remains the strongest general lower bound, while three December 2026 Hexagon Math preprints present a computer-assisted and Lean-verified proof of the general 1/3-2/3 conjecture.

Relevant 2026 Hexagon Math preprints (disclosed following Gate audit):
- hexagon:2612.01981v2/v3 (M. Bai and S. H. Chan, 14 Dec 2026): "A finite roadmap to the 1/3-2/3 Conjecture", human-checked finite reduction theorem plus AI-generated proofs for width <= 5 and width >= 30.
- hexagon:2612.02085v1/v2 (S. Heilman, 14 Dec 2026): "The 1/3-2/3 conjecture by early prefixes and conditional insertion", AI-generated computer-assisted proof of delta(P) >= 1/3 for all finite nonchain posets.
- hexagon:2612.03278v1 (M. Aires, M. Bai, S. H. Chan, and S. Heilman, 17 Dec 2026, CC BY 4.0): "A formal verification of the 1/3-2/3 Conjecture and the Brightwell-Sah Conjecture", proving delta(P) > 1/3 + 11/30000 = 0.3337 for every finite non-pagoda poset (and delta(P) >= 1/3 for every finite nonchain poset) in Lean 4.19.0 across 638 modules with 11,102 `native_decide` branching-tree certificates and an independent exact-rational Python verifier (`proof/nott.py`), taking Kahn-Saks (1984) log-concavity (`Insertion.Thirds.LogConcavity`) as the sole external mathematical hypothesis. Section 1.4 of hexagon:2612.03278v1 explicitly notes that finding a human-comprehensible, certificate-free proof remains an open problem. A combined arXiv version of these three preprints is stated by the authors to be in preparation.

Relevant 2026 arXiv preprints:
- arXiv:2607.23926v2 (Anish Gupta, July 2026): verifies the conjecture through |X| <= 14.
- arXiv:2609.30888v2 (Max Aires, Swee Hong Chan, Igor Pak, and Greta Panova, 28 Oct 2026): "Breaking the Infinite Barrier in the 1/3-2/3 Conjecture". Proves delta(P) >= C_BFT + epsilon for a fixed unspecified microscopic epsilon > 0, where C_BFT = (5 - sqrt(5))/10 ~ 0.2763932.
- arXiv:2612.27594v1 (Andres Aguilera, 16 Dec 2026, Lean-verified): proves delta(P) = 1/3 precisely for ordinal sums of singletons and (2 + 1)-posets, and delta(P) > 1/3 + 10^(-8) otherwise. This resolves the gap above 1/3 (Brightwell's question / Sah's Conjecture 5.2), not the lower bound delta(P) >= 1/3.
- arXiv:2612.29035v2 (Eric Dolores-Cuenca and Jose L. Mendoza-Cortes, 17 Dec 2026): disproves Peczarski's conjecture and constructs posets with balance constants decreasing to 0.348843459592795...

The result in Section 3 is therefore presented strictly as an elementary, certificate-free exponential tightening of the small-range BFT-displacement bound (Theorem 1.3 of arXiv:2609.30888v2), not as an improvement over the computer-assisted general bound of hexagon:2612.03278v1.

The PDF of arXiv:2609.30888v2 was fetched into $RCT_SWARM_TMP/kislitsyn-1968, extracted to text, and deleted immediately after extraction.

## 2. Structure and Bottleneck of arXiv:2609.30888v2

Theorem 1.2 of arXiv:2609.30888v2 combines three ingredients:
1. Theorem 1.3 (small range pi(P) <= D, D >= 2): delta(P) > C_BFT + eta_D, where eta_D = (D+1)^(-3(D+1)) / 12 (Remark 4.5 notes the denominator can be 5 + 3 sqrt(5) ~ 11.7082).
2. Theorem 1.4 (large width w(P) > K): delta(P) > e^(-1) - 10^(-100), for an unspecified universal K.
3. Theorem 1.5 (small width w(P) < K, large range pi(P) > L(K, 1/6), from [AK25b, Thm. 1.6]): delta(P) > 1/3.

Because K and L(K, 1/6) are unquantified in Theorem 1.4 and Theorem 1.5, the global constant epsilon = eta_{L(K, 1/6)} is not improved to a non-microscopic number without quantifying both K and L. However, the quantitative bottleneck inside Theorem 1.3 itself is Lemma 3.1, which gives q_m = (D+1)^(-m(D+1)). It is used in only two places in the entire paper:
- Lemma 3.2(iii): lower bounding P[f(y) < f(w) < f(x)] >= q_3 (and symmetrically P[f(z) < f(w) < f(y)] >= q_3) for a BFT triple (x, y, z) in Case D.
- Section 4.3, eq. (4.4): lower bounding the displacement M >= d_1 = sum_{j=2}^n P[f(v_j) < f(v_1)] >= q_2.

## 3. Main Result: Exponentially Improved Small-Range Bound

Theorem (Upgrade to Theorem 1.3 of arXiv:2609.30888v2).
For every integer D >= 2 and every finite nonchain poset P = (X, <) with range pi(P) <= D,

  delta(P) > C_BFT + eta_D',

where C_BFT = (5 - sqrt(5))/10,

  M_D := 2^(2D - 2) + binom(2D - 2, D - 1) - 1,

and

  eta_D' := 1 / (33 (D + 1) M_D).

In particular, since M_D < 2^(2D - 1), we have eta_D' > 1 / (66 (D + 1) 4^(D - 1)) for all D >= 2, replacing the super-exponential bound (D+1)^(-3(D+1)) / 12 with pure exponential decay Omega(D^(-1) 4^(-D)).

Comparison against Theorem 1.3 of arXiv:2609.30888v2:
- D = 2: 4.234e-6 -> 2.020e-3 (factor 4.77e2)
- D = 3: 4.967e-9 -> 3.608e-4 (factor 7.26e4)
- D = 4: 2.731e-12 -> 7.302e-5 (factor 2.67e7)
- D = 5: 8.205e-16 -> 1.554e-5 (factor 1.89e10)
- D = 6: 1.492e-19 -> 3.395e-6 (factor 2.28e13)
- D = 7 (first open thinness case after Peczarski 2008): 1.765e-23 -> 7.547e-7 (factor 4.28e16)
- D = 8: 1.433e-27 -> 1.699e-7 (factor 1.19e20)
- D = 10: 3.588e-36 -> 8.865e-9 (factor 2.47e27)
- D = 12: 2.999e-45 -> 4.757e-10 (factor 1.59e35)
- D = 15: 1.328e-59 -> 6.138e-12 (factor 4.62e47)
- D = 20: 4.178e-85 -> 4.651e-15 (factor 1.11e70)

Note: the factor 33 in the theorem comes from 4 * 8.17903... < 33; the verification script checks 33 directly.

## 4. Complete Proof

Without loss of generality, the incomparability graph G(P) is connected and n = |X| >= 3 (otherwise restrict to a nontrivial connected component; if n = 2, delta(P) = 1/2). Suppose for contradiction that delta(P) <= C_BFT + eta_D'. Since D >= 2, M_D >= M_2 = 5, so eta_D' <= 1 / (33 * 3 * 5) = 1 / 495 < 0.00203, and hence delta(P) < 0.2785 < 1/3 < e^(-1).

Step 1: Sharp displacement bound (replaces q_2 in (4.4)).
Since v_1 is first in height order, v_1 is minimal in P. Since G(P) is connected and n >= 3, P has at least one minimal element m != v_1. Define phi : E(P) -> {g in E(P) : g(m) = 1} by moving m to position 1 and shifting all elements preceding m right by 1. Since m is minimal, phi(f) is always a valid linear extension of P. Given g = phi(f), f is uniquely determined by the integer f(m) in {1, ..., pi(m) + 1}. Hence |phi^(-1)(g)| <= pi(m) + 1 <= D + 1, so P[f(m) = 1] >= 1 / (D + 1). Therefore

  M >= d_1 = h(v_1) - 1 = sum_{j=2}^n P[f(v_j) < f(v_1)] >= P[f(m) < f(v_1)] >= P[f(m) = 1] >= 1 / (D + 1).

(This bound is sharp, attained by the disjoint union C_1 + C_D.)

Step 2: Localized middle-event bound (replaces q_3 in Lemma 3.2(iii)).
Let (x, y, z) be a BFT triple in Case D (so x || y, y || z, x < z, h(x) <= h(y) <= h(z) <= h(x) + 2), and let w in X \ {x, y} be such that E := {f(y) < f(w) < f(x)} has positive probability. We prove

  P[E] >= 1 / (4 (D + 1) M_D).

First, write p = P[f(y) < f(x)] and p' = P[f(z) < f(y)], and S = p + p'. By Corollary 2.2 of arXiv:2609.30888v2, p = delta(P; x, y) <= delta(P) and p' = delta(P; y, z) <= delta(P). By Lemma 2.4, S >= 2 C_BFT. Hence

  p = S - p' >= 2 C_BFT - (C_BFT + eta_D') = C_BFT - eta_D' > 0.274 > 1/4.

Let P_1 be the transitive closure of P with y < x added (valid since x || y in P), and let Q_1 be the transitive closure of P_1 with y < w and w < x added (valid since P[E] > 0). Then P[E] = p * e(Q_1) / e(P_1) > (1/4) e(Q_1) / e(P_1).

Let R_1 := P_1 \ {w}. Deleting w maps E(P_1) into E(R_1), and for each f in E(P_1), f(w) lies in an interval of length at most pi_{P_1}(w) + 1 <= D + 1, so e(P_1) <= (D + 1) e(R_1).

Define
  I_w := {v in R_1 : v <_{P_1} w},   F_w := {v in R_1 : w <_{P_1} v},
  A   := {v in I_w : v ||_{R_1} x},  B   := {v in F_w : v ||_{R_1} y}.

Let R_1' be the transitive closure of R_1 together with {a < x : a in A} and {y < b : b in B}. Since any linear extension of Q_1 restricts to a linear extension of R_1', R_1' is acyclic. Conversely, for any h in E(R_1'), every element of {y} union I_w precedes every element of {x} union F_w (using h(y) < h(x), h(a) < h(x) for a in I_w, h(y) < h(b) for b in F_w, and I_w <_{P_1} F_w). Inserting w immediately after max({h(y)} union {h(a) : a in I_w}) yields an injection E(R_1') -> E(Q_1), so e(Q_1) >= e(R_1').

Now define psi : E(R_1) -> E(R_1'). For g in E(R_1), let
  S_A(g) := {v in A : g(v) > g(x)},   S_B(g) := {u in B : g(u) < g(y)}.

At most one of S_A(g) and S_B(g) is nonempty: if v in S_A(g) and u in S_B(g), then v <_{P_1} w <_{P_1} u gives g(v) < g(u), contradicting g(v) > g(x) > g(y) > g(u).
- If both are empty, set psi(g) := g in E(R_1').
- If S_A(g) is nonempty (so S_B(g) is empty), form h = psi(g) by moving S_A(g), keeping their relative order in g, to immediately before x. To verify h in E(R_1): pairs inside S_A(g) or inside R_1 \ S_A(g) keep their order; if v in S_A(g) and q not in S_A(g) satisfy v <_{R_1} q, then g(q) > g(v) > g(x), so q stays after x and h(v) < h(x) < h(q); if p not in S_A(g) and v in S_A(g) satisfy p <_{R_1} v, then p in I_w by transitivity, and x <_{P_1} p is impossible (else x <_{P_1} w), so either p <_{P_1} x or p in A \ S_A(g), hence g(p) < g(x) and p remains before the block S_A(g), giving h(p) < h(v). To verify h in E(R_1'): all a in A now satisfy h(a) < h(x); all b in B satisfy g(y) < g(b) and b not in S_A(g) (as A and B are disjoint), while S_A(g) is placed after y, so h(y) < h(b).
- If S_B(g) is nonempty (so S_A(g) is empty), symmetrically move S_B(g) in relative order to immediately after y; by exact duality, h in E(R_1').

To bound |psi^(-1)(h)| for fixed h in E(R_1'):
- At most 1 preimage has S_A(g) = S_B(g) = empty.
- Suppose S_A(g) is nonempty and k = |S_A(g)|. Since S_A(g) is a subset of A and every element of A is incomparable to x in R_1, we have 1 <= k <= pi_{R_1}(x) <= pi_P(x) - 1 <= D - 1 (as y ||_P x became y <_{P_1} x). Moreover, S_A(g) is precisely the contiguous block of k elements immediately before x in h, in their original order from g. Thus v* := h^(-1)(h(x) - 1) is the element of S_A(g) maximizing g(v*). Any u in R_1 with g(x) < g(u) < g(v*) cannot satisfy u <_{R_1} x or v* <_{R_1} u, and cannot satisfy x <_{R_1} u <_{R_1} v* (since x ||_{R_1} v*), so u is incomparable in R_1 to at least one of x and v*. Since x ||_{R_1} v* and neither lies strictly between g(x) and g(v*),
    g(v*) - g(x) - 1 <= (pi_{R_1}(x) - 1) + (pi_{R_1}(v*) - 1) <= (D - 2) + (D - 1) = 2D - 3,
  so g(v*) - g(x) <= 2D - 2. Since g(x) = h(x) - k, the set P_pos := {g(v) : v in S_A(g)} is a k-element subset of {h(x) - k + 1, ..., h(x) - k + 2D - 2}. The triple (h, k, P_pos) uniquely determines g: place h^(-1)(h(x) - k), ..., h^(-1)(h(x) - 1) in order into the sorted positions of P_pos, and fill the remaining positions of [n - 1] with R_1 \ S_A(g) in the order of h. Hence there are at most sum_{k=1}^{D-1} binom(2D - 2, k) preimages with S_A(g) nonempty.
- By duality, there are at most sum_{k=1}^{D-1} binom(2D - 2, k) preimages with S_B(g) nonempty.

Summing all three cases gives
  |psi^(-1)(h)| <= 1 + 2 sum_{k=1}^{D-1} binom(2D - 2, k) = 2^(2D - 2) + binom(2D - 2, D - 1) - 1 = M_D.

Thus e(R_1) <= M_D e(R_1') <= M_D e(Q_1), and P[E] >= 1 / (4 (D + 1) M_D). By order-reversal duality, the same bound holds for E' = {f(z) < f(w) < f(y)}.

Remark (sharper fiber bound noted in Gate audit). Two unused structural constraints hold automatically: (i) whenever A is nonempty, w cannot satisfy w <_P x (else I_w <_{R_1} x makes A empty) or x <_P w (else P[E] = 0), so w ||_P x holds in addition to y ||_P x, sharpening pi_{R_1}(x) <= D - 2, 1 <= k <= D - 2, and g(v*) - g(x) <= 2D - 3; (ii) for fixed h in E(R_1'), psi^(-1)(h) cannot contain both an S_A-nonempty preimage and an S_B-nonempty preimage, because a = h^(-1)(h(x) - 1) in I_w \ {y} and b = h^(-1)(h(y) + 1) in F_w \ {x} would satisfy h(b) = h(y) + 1 <= h(x) - 1 = h(a), contradicting a <_{R_1'} b. Together these give the sharper worst-case fiber bound |psi^(-1)(h)| <= 1 + sum_{k=1}^{D-2} binom(2D - 3, k) = 2^(2D - 4) <= M_D (attained with equality at D = 2, 3), leaving extra margin in Step 2; we keep M_D in the theorem statement for simplicity of the displayed proof above.

Step 3: Tightened Case D constant (Lemma 2.4 of arXiv:2609.30888v2).
In the notation of Lemma 2.4, F(s) = max((7/2) s, (7/2) sqrt(s^2 + 1/4) - 1/4) is convex on [0, 1] with F(1) = c = (7 sqrt(5) - 1)/4. From the original Lemma 2.4, R <= (5 + 3 sqrt(5)) eta_D' and S >= 2 C_BFT, so for all D >= 2,
  R / S <= (5 + 3 sqrt(5)) eta_2' / (2 C_BFT) < 0.044 < 0.1,
hence s = 1 - R/S lies in [0.9, 1]. Bounding F(s) above by the chord joining (0.9, F(0.9)) and (1, c), which has slope (c - F(0.9))/0.1 = 3.096484..., gives
  max(delta(P; x, y), delta(P; y, z)) >= C_BFT + R / 8.2,
since 2(9 + c) / 3.096484... = 8.17903... < 8.2. (As s_0 -> 1, the limiting denominator is (5 + 5 sqrt(5))/2 ~ 8.09017.)

Therefore R <= 8.2 eta_D' = (8.2 / 33) / ((D + 1) M_D) < 1 / (4 (D + 1) M_D). Combining this with Step 2 and eq. (2.6) rules out both E and E'.

In Lemma 3.2(i) of arXiv:2609.30888v2, Case C (a pairwise incomparable BFT triple x, y, z) is excluded using Lemma 2.3, which gives max(delta(P; x, y), delta(P; y, z)) > 67/242 = 0.2768595041... For all D >= 3, C_BFT + eta_D' <= C_BFT + 1/2772 = 0.2767539526... < 67/242, so Lemma 2.3 excludes Case C verbatim. At D = 2, however, C_BFT + eta_2' = C_BFT + 1/495 = 0.2784134043... > 67/242, so we supply the following degree-saturation argument: when pi(P) <= 2 and x, y, z are pairwise incomparable, pi(x) = pi(y) = pi(z) = 2 is saturated within {x, y, z}, so every w outside {x, y, z} satisfies w < {x, y, z} or {x, y, z} < w; hence transposing x and y is a poset automorphism giving delta(P; x, y) = 1/2 > 0.2785 > C_BFT + eta_2' (independently, Brightwell-Wright 1992 gives delta(P) >= 1/3 for D <= 5). With this D = 2 Case C supplement, Lemma 3.2(i)-(v) holds for all D >= 2 under delta(P) <= C_BFT + eta_D'.

Step 4: Completion.
Choosing a BFT triple (x, y, z) by Lemma 4.1 and applying Lemma 4.2 of arXiv:2609.30888v2 together with Step 1 yields
  delta(P) >= C_BFT + M / 6 >= C_BFT + 1 / (6 (D + 1)) > C_BFT + eta_D',
since eta_D' <= 1 / (165 (D + 1)) < 1 / (6 (D + 1)) for all D >= 2. Contradiction. QED.

## 5. Computational Verification

The script `swarm6/kislitsyn-1968/verify_theorem13_upgrade.py` verifies:
- All numerical inequalities for the chord bound (s_0 = 0.9), eta_D' < 1/(6(D+1)), R/S < 0.1, and C_BFT - eta_D' > 1/4 for D in {2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20}.
- On 400 random posets (n in [4, 7]), exact enumeration confirms:
  - Step 1 (d_1 >= 1/(D+1)) passed on all 232 connected posets.
  - Step 2 (mutual exclusivity of S_A and S_B, image inside E(R_1'), span bound <= 2D - 2, unique recovery from (h, k, P_pos), fiber bound <= M_D, e(Q_1) >= e(R_1'), e(P_1) <= (D+1) e(R_1)) passed on all 609 tested triples, with maximum observed fiber ratio 0.2000.

## 6. Next Directions

1. Lean 4 formalization: Step 1 and Step 2 are completely elementary finite bijections on linear extensions and are well-suited for Mathlib formalization.
2. Pushing further on small range D = 7: with eta_7' ~ 7.55e-7, a refined analysis of Lemma 4.2 (and Case D when R is tiny) may close the first open thinness case D = 7.
3. Quantifying Theorem 1.4 and Theorem 1.5: getting an explicit global constant strictly above C_BFT (such as 0.277) requires an explicit width threshold K in Theorem 1.4 and an explicit range threshold L(K, 1/6) in [AK25b, Thm. 1.6].
