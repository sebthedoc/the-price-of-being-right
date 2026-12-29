# Release notes: v53.221

Date: 29 December 2026, 19:33 UTC

Problem 285 (`part`, `cs.GT`, Sig 4/5): `muhammad-joseph-rpd-state-costs`.
Source: Omar Muhammad and Amrit Mahendra Joseph (2026), in `arXiv:2611.36033v1` (`cs.GT`, 26 November 2026), Section 5, p. 7.

- Proves the first conjecture affirmatively and unconditionally: for all Prisoner's Dilemma payoffs `T > R > P > S` with `2R > T + S`, every non-defection semi-perfect equilibrium (SPE) at state cost `lambda > 0` with machine size `n >= 2` satisfies the universal bound `lambda <= (T - R)/n`, without requiring `2P <= R + S`.
- Consequently, in the regular regime `2P <= R + S` (where `T > R` implies `2P <= R + S < T + S`, so `T + S <= 2P` is vacuous), `lambda_3 = lambda_alt = (T - R)/2`.
- Elementary proof: reduces the eventual joint cycle to a single `n`-cycle on `{(C, D), (D, C)}` with `1 <= c <= d`, builds a cyclic potential `Phi : Z/nZ -> R` maximized at `k^* = i^* + 1`, rules out `w[j^*] = C` at `j^* = off(i^*)` via Lemma 2, and constructs an explicit `(L - 1)`-state state-merging Moore machine `M'` yielding `s * lambda <= (T - R)/L` and `L * s >= n`.
- Prior literature check: Zenodo `24980910` (Henry Chan Jung, 9 December 2026) reports finite tests and explicitly leaves threshold equalities for arbitrary finite machines open.
- Remains open: the second conjecture `lambda_4 = max{lambda_2, lambda_alt}` for Nash equilibrium (NE) in the regular regime `2P <= R + S`.
- Verification: independently audited in `swarm6/gate/muhammad-rpd/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11332`. Independent Python script verified 5,000 exact `fractions.Fraction` Moore-machine simulations (seed `20261229`) with 0 failures. No Lean 4 formalisation yet.
- Counts: 271 solved open problems (193 in full, 78 in part).

Links:
- [Problem 285 page](https://sebthedoc.github.io/the-price-of-being-right/solved/muhammad-joseph-rpd-state-costs.html)
- [PROOF.md](../proofs/open-problems-solved/muhammad-joseph-rpd-state-costs/PROOF.md)
- [README.md](../proofs/open-problems-solved/muhammad-joseph-rpd-state-costs/README.md)
