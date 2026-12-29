# Proof: |V(P) cap V(C)| >= 8 for All k-Connected Graphs with k >= 8

Problem 282 (`zhan-longest-path-cycle-intersection`, status: part, `math.CO`, Sig 4/5, Edition `v53.218`).

Source: Xingzhi Zhan, "Intersection of a longest path and a longest cycle in a k-connected graph", `arXiv:2612.14683v1` (`math.CO`, 8 Dec 2026, 8 pages), Section 1, Conjecture 1, p. 1.

## 1. Statement and Scope

Conjecture 1 (Section 1, p. 1, verbatim):

> Let k >= 2 be an integer. A detour and a cummerbund in a k-connected graph always have at least k common vertices.

Here a detour is a longest path P and a cummerbund is a longest cycle C in a finite simple graph G. In standard notation, the conjecture asserts that |V(P) cap V(C)| >= k for every integer k >= 2 and every k-connected graph G.

In Theorem 1 (p. 2), Zhan proves the conjecture for 2 <= k <= 7. In a remark on p. 2, Zhan notes without proof that the same ideas yield a more involved proof for k = 8 and that k = 9 admits a computer-assisted proof.

This entry supplies a complete, self-contained, exact-integer verified proof of the case t = 7, which establishes:

Theorem. For every integer k >= 8 and every k-connected finite simple graph G, every longest path P and every longest cycle C satisfy |V(P) cap V(C)| >= 8. In particular, Conjecture 1 holds for k = 8, advancing the proved range from 2 <= k <= 7 to 2 <= k <= 8.

What remains open: Conjecture 1 for all k >= 9. No Lean 4 formalisation exists yet.

## 2. Reduction to t = 7

Let S = V(P) cap V(C) and t = |S|. Assume for contradiction that k >= 8 and t <= 7. Then t < k, so G - S is connected. Let p = e(P) and c = e(C). Since G is k-connected, Dirac's theorem gives c >= k + 1 >= 9 > 7 >= t. Form the multigraph G' = G + f by adding a new edge f between the endpoints of P with weight w(f) = c - p <= 1 (possibly negative if p > c), duplicating each edge in E(P) cap E(C), and giving every original edge weight 1. Then every simple cycle in G' has weight at most c.

Contracting each track between consecutive vertices of S along P + f and along C yields a 4-regular multigraph H on t vertices formed by the union of a red Hamilton cycle R = (0, 1, ..., t-1, 0) and a blue Hamilton cycle B. Because Zhan's Theorem 1 rules out all t in {0, 1, ..., 6} whenever t < k and c >= 9, it remains only to rule out t = 7.

Up to dihedral symmetries of R, there are 39 orbits of pairs (R, B) at t = 7, partitioning all 6!/2 = 360 unoriented labeled cyclic orders.

## 3. Resolution of All 39 Dihedral Orbits

1. Ordinary partition (Exchange 1 and Exchange 2): rules out 27 of 39 orbits (227 of 360 orders).
2. Single-step two-family separation A of size 2 inside a complementary tour (analogous to Zhan's `014523` / `013254` at t = 6): rules out 2 orbits (28 of 360 orders):
   - `0136254_14`: A = {(5, 6, R), (1, 3, B)}, inside the complementary tour {(2, 3, R), (5, 6, R), (0, 1, B), (1, 3, B), (2, 6, B), (4, 5, B), (0, 4, B)}.
   - `0136524_14`: A = {(4, 5, R), (1, 3, B)}, inside the complementary tour {(2, 3, R), (4, 5, R), (0, 6, R), (0, 1, B), (1, 3, B), (5, 6, B), (2, 4, B)}.
3. Two-part valid splits of the single edges (analogous to Zhan's `015342` at t = 6): rules out 3 orbits (28 of 360 orders):
   - `0126453_7`: Part 1 = ({06, 23}, {03, 26}), Part 2 = ({34, 56}, {35, 46}); all opposite pairs share a site (Exchange 1).
   - `0132465_7`: Part 1 = ({06, 45}, {05, 46}), Part 2 = ({12, 34}, {13, 24}); all opposite pairs share a site (Exchange 1).
   - `0135462_14`: Part 1 = ({34, 56}, {35, 46}), Part 2 = ({06, 12, 23}, {02, 13, 26}); all opposite pairs share a site except (06_R, 13_B), resolved by Exchange 2 using R1 = 0126543, R2 = 6543201 when int(Q) avoids {35, 46}, and R1 = 0126453, R2 = 6453201 when int(Q) avoids {34, 56}.
4. Unoccupied-forcing bootstrap and exact integer Farkas dual certificates: rules out the remaining 7 orbits (77 of 360 orders).

Total: 39/39 orbits (360/360 orders).

## 4. The Final 7 Orbits

The final 7 orbits all contain at least 3 doubled edges. Write D for the set of doubled edges and S1 for the set of all single tracks of both colors. We use the non-complementary cycle inequalities wt(D') <= c together with:
- w(e) >= 1 for every track e != f (with w(f) = c - p <= 1),
- w(e) <= 1 for every unoccupied track e (valid even if e contains f),
- w1a >= 1, w1b >= 1 (resp. w2a >= 1, w2b >= 1) on occupied tracks T1 (resp. T2) split at an internal vertex by a connecting path Q, except on the single subpath that may contain f,
- c >= k + 1 >= 9.

For any simple cycle D' in the subdivided multigraph sub_H + Q that uses Q, D' uses at most one copy of each doubled edge d' of H. Replacing a Q-touching copy of d' by its equal-weight Q-free parallel copy (valid even if f lies on d'_R, since swapping d'_R and d'_B gives complementary tours of weight c) preserves wt(D'), so every Q-cycle inequality wt(D') <= c holds.

### 4.1 Step 1: Forcing Z0 Unoccupied

Let Z0 be the subset of doubled edges with zero surviving pairs to S1 under Exchange 1 and Exchange 2.

- For the 6 orbits `0125634_7`, `0125643_14`, `0132564_14`, `0132645_14`, `0143652_14`, and `0156342_7` (70/360 orders), we also have surv(Z0 x (D \ Z0)) = 0, asserted explicitly by `verify_zero_cross_between_sets` in `verify_t7_all39.py`. Applying Zhan's two-family separation lemma to Z0 versus S1 U (D \ Z0): if both families have an occupied track, a shortest path Q in G - S between them has int(Q) disjoint from every track of H, and the joined pair is killed by Exchange 1 or Exchange 2. If no track outside Z0 is occupied, then every track outside Z0 has weight <= 1; if no d in Z0 had both copies occupied, every d in Z0 would have an unoccupied copy of weight <= 1 and hence equal weight w(d_R) = w(d_B) <= 1, giving wt(B) <= 7 < 9 <= c, contradiction. Thus some d in Z0 has both copies occupied, and taking Q shortest in the ordinary partition hits opposite copies of some d' in Z0 while avoiding all tracks outside Z0, killed by Exchange 1. Hence every track in Z0 is unoccupied.

- For `0124365_7` (weight 7/360, where Z0 = {(3, 4), (5, 6)}, D \ Z0 = {(0, 1), (1, 2)}, and surv(Z0 x (D \ Z0)) = 8), assume for contradiction that some track in Z0 is occupied. If no track in S1 is occupied, then as above some doubled edge has both copies occupied and a shortest path Q in the ordinary partition avoids all of S1 and at least one copy of every other doubled edge, killed by Exchange 1. Otherwise both Z0 and S1 contain occupied tracks. Let Q be a shortest path in G - S between int(Z0) and int(S1). By minimality, e(Q) >= 1 and int(Q) misses S, every track in Z0, and every track in S1.
  - Subcase 1a: int(Q) misses at least one copy of every d' in D \ Z0. Then Q joins some T1 in Z0 to some T2 in S1, and `verify_zero_cross_by_ex12` confirms surv(Z0 x S1) = 0. If T1 and T2 share a site (Exchange 1), replacing any Q-touching copy of d' in D \ Z0 by its Q-free copy in both complementary tours yields two tours U1, U2 of weight c avoiding int(Q) and separating T1 from T2, producing two simple cycles of total weight 2c + 2e(Q) > 2c. If T1 and T2 are vertex-disjoint (Exchange 2), each Hamilton path R1, R2 uses at most one copy of any d' in D \ Z0, and replacing any Q-touching copy by its equal-weight Q-free copy preserves simplicity, endpoints, and total weight, yielding two simple cycles of total weight 2c + 2e(Q) > 2c.
  - Subcase 1b: int(Q) hits both copies of some d' in D \ Z0. Pick u, v in int(Q) on opposite copies of the same doubled edge d'' in D \ Z0 minimizing distance along Q, and let Q' be the (u, v)-subpath. Then e(Q') >= 1 (distinct tracks have disjoint interiors), int(Q') misses both d''_R and d''_B and at least one copy of every other doubled edge in (D \ Z0) \ {d''} (by minimality along Q), and int(Q') misses all of Z0 and all of S1 (since int(Q') is a subset of int(Q)). The two tours U1 = {d''_R} U {Q'-free copy of each d in D \ {d''}} U {red side of S1} and U2 = {d''_B} U {Q'-free copy of each d in D \ {d''}} U {red side of S1} each have weight c, avoid int(Q'), and separate d''_R from d''_B. Since d''_R and d''_B share both endpoints, Exchange 1 yields two simple cycles of total weight 2c + 2e(Q') > 2c, a contradiction.

Thus every track in Z0 is unoccupied in all 7 orbits.

### 4.2 Step 2: Secondary Forcing for `0132564_14` and `0125643_14`

- In `0132564_14` (Z0 = {(2, 3), (5, 6)}, D \ Z0 = {(0, 1)}), if some track of `(0, 1)` is occupied, then some track of S1 must also be occupied (otherwise wt(B) <= 7 < 9 <= c unless both copies of `(0, 1)` are occupied, killed by Exchange 1). Taking Q shortest between `{(0, 1)}` and S1 gives int(Q) disjoint from all tracks of H, and all 4 surviving pairs in `{(0, 1)} x S1` are refuted by exact integer Farkas certificates for every placement of f on R. Thus `(0, 1)` is forced into Z = {(0, 1), (2, 3), (5, 6)}.
- In `0125643_14` (Z0 = {(5, 6)}, D \ Z0 = {(0, 1), (1, 2), (3, 4)}), we have surv({(3, 4)} x {(0, 1), (1, 2)}) = 0 (asserted in `verify_t7_all39.py`). When f does not lie on `(0, 6, R)`, applying two-family separation to `{(3, 4)}` versus S1 U `{(0, 1), (1, 2)}` yields a shortest path Q avoiding all tracks of H; every pair in `{(3, 4)} x {(0, 1), (1, 2)}` is killed by Exchange 1/2, and all 4 surviving pairs in `{(3, 4)} x S1` are refuted by exact integer Farkas certificates for all f != `(0, 6, R)`. (If no track in S1 U `{(0, 1), (1, 2)}` is occupied, then both copies of `(3, 4)` are occupied and Exchange 1 applies.) Thus `(3, 4)` is forced into Z = {(3, 4), (5, 6)} whenever f != `(0, 6, R)`.

### 4.3 Step 3: Closing All Surviving Ordinary-Partition Pairs

With Z established as unoccupied, take Q shortest between opposite tracks of the ordinary partition. Every surviving ordinary-partition pair (e1, e2) is refuted by an exact integer Farkas dual certificate valid for every placement of f on R (in `0125643_14`, the subcase f = `(0, 6, R)` is refuted directly with Z = {(5, 6)}).

Orbit-by-orbit summary:
- `0124365_7`: Z = {(3, 4), (5, 6)}; both ord_surv pairs refuted for all 7 choices of f.
- `0125634_7`: Z = {(3, 4), (5, 6)}; all 3 ord_surv pairs refuted for all 7 choices of f.
- `0125643_14`: Z = {(5, 6)}; if f != (0, 6, R), all 4 cross pairs of (3, 4) refuted giving Z = {(3, 4), (5, 6)} and both ord_surv pairs refuted; if f = (0, 6, R), both ord_surv pairs refuted directly with Z = {(5, 6)}.
- `0132564_14`: Z0 = {(2, 3), (5, 6)} forces (0, 1) (all 4 cross pairs refuted for all f), giving Z = {(0, 1), (2, 3), (5, 6)}; both ord_surv pairs refuted for all 7 choices of f.
- `0132645_14`: Z = {(2, 3), (4, 5)}; both ord_surv pairs refuted for all 7 choices of f.
- `0143652_14`: Z = {(0, 1), (3, 4), (5, 6)}; all 3 ord_surv pairs refuted for all 7 choices of f.
- `0156342_7`: Z = {(0, 1), (3, 4), (5, 6)}; all 4 ord_surv pairs refuted for all 7 choices of f.

## 5. Exact-Integer Verification

Running `python3 verify_t7_all39.py` (standard library only, zero floating point) verifies all 39/39 dihedral orbits (360/360 orders) and all 202/202 exact integer Farkas dual certificates:
- Every H-cycle term is a simple cycle in H.
- Every Q-path term is a simple path in H - {e1, e2} between endpoints of e1 and e2.
- Every multiplier is a positive integer.
- Every bound obeys the exact f-placement and Z-membership rules.
- The integer linear combination of left-hand sides is identically zero on all 17 variables, and the integer right-hand side is strictly negative.

The independent gate audit confirmed zero uses of `cge9` and confirmed that all 107 parallel-copy uses in Q-path terms occur exclusively in `0125643_14` and `0132564_14` Step 2 where two-family separation makes int(Q) disjoint from all tracks of H.

## 6. Verification Record

Independently audited in `swarm6/gate/zhan-lp/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11329`. No Lean 4 formalisation yet.

Files in this directory:
- `PROOF.md`: this proof write-up.
- `README.md`: short summary and file list.
- `verify_t7_all39.py`: standalone exact-integer verifier (exit 0, standard library only).
- `t7_certs.py`: all 202 exact integer Farkas dual certificates.
