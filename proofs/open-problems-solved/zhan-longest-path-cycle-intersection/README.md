# zhan-longest-path-cycle-intersection (Problem 282, part)

Source: Xingzhi Zhan, "Intersection of a longest path and a longest cycle in a k-connected graph", `arXiv:2612.14683v1` (`math.CO`, 8 Dec 2026, 8 pages), Section 1, Conjecture 1, p. 1.

Status: solved in part (`math.CO`, Sig 4/5, Edition `v53.218`). Independently audited in `swarm6/gate/zhan-lp/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11329`. No Lean 4 formalisation yet.

Summary:
- Proves `|V(P) cap V(C)| >= 8` for every k-connected finite simple graph with `k >= 8`, settling Conjecture 1 for `k = 8` and advancing Zhan's proved range from `2 <= k <= 7` to `2 <= k <= 8`.
- Rules out all 39/39 dihedral orbits (360/360 unoriented labeled cyclic orders) at `t = 7`: 27 ordinary partition (227/360 orders), 2 single-step two-family `|A| = 2` (28/360 orders), 3 two-part valid splits (28/360 orders), and 7 unoccupied-forcing plus exact integer Farkas dual certificates (77/360 orders; 202/202 certificates).
- Closes orbit `0124365_7` (weight 7/360) via a shortest-path Subcase 1a/1b lemma on `Q` between `int(Z0)` and `int(S1)`.
- Note: Zhan mentions without proof (p. 2) that the same ideas extend to `k = 8`.
- What remains open: Conjecture 1 for `k >= 9`.

Files:
- `PROOF.md`: complete proof write-up covering all 39 orbits, the two-family separation lemma, and the `0124365_7` Subcase 1a/1b lemma.
- `verify_t7_all39.py`: standalone exact-integer verifier (standard library only, zero floating point, exit 0).
- `t7_certs.py`: 202 exact integer Farkas dual certificates.
