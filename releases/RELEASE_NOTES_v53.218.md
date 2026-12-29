# Release notes: v53.218

Date: 29 December 2026 (19:14 UTC)

Problem 282 (`part`, `math.CO`, Sig 4/5): `zhan-longest-path-cycle-intersection`.
Source: Xingzhi Zhan (2026), in `arXiv:2612.14683v1` (`math.CO`, 8 Dec 2026), Section 1, Conjecture 1, p. 1.

- Proves `|V(P) cap V(C)| >= 8` for every k-connected finite simple graph with `k >= 8`, settling Conjecture 1 for `k = 8` and advancing Zhan's proved range from `2 <= k <= 7` to `2 <= k <= 8`. (Zhan mentions without proof on p. 2 that the same ideas extend to `k = 8`.)
- Rules out all `39/39` dihedral orbits (`360/360` unoriented labeled cyclic orders) at `t = 7`: `27` ordinary partition (`227/360` orders), `2` single-step two-family `|A| = 2` (`28/360` orders), `3` two-part valid splits (`28/360` orders), and `7` unoccupied-forcing plus exact integer Farkas duals (`77/360` orders; `202/202` certificates).
- Closes the `0124365_7` orbit (`7/360` orders) via a shortest-path Subcase 1a/1b lemma on `Q` between `int(Z0)` and `int(S1)`.
- Standalone exact-integer verification (`verify_t7_all39.py` and `t7_certs.py`, zero floating point, standard library only) exits with code 0.
- What remains open: Conjecture 1 for `k >= 9`.
- Verification: independently audited in `swarm6/gate/zhan-lp/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11329`. No Lean 4 formalisation yet.
- Counts: 268 solved open problems (192 in full, 76 in part).

Links:
- [Problem 282 page](https://sebthedoc.github.io/the-price-of-being-right/solved/zhan-longest-path-cycle-intersection.html)
- [PROOF.md](../proofs/open-problems-solved/zhan-longest-path-cycle-intersection/PROOF.md)
- [README.md](../proofs/open-problems-solved/zhan-longest-path-cycle-intersection/README.md)
- [verify_t7_all39.py](../proofs/open-problems-solved/zhan-longest-path-cycle-intersection/verify_t7_all39.py)
- [t7_certs.py](../proofs/open-problems-solved/zhan-longest-path-cycle-intersection/t7_certs.py)
