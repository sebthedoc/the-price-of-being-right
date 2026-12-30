> Priority note (30 December 2026). Earlier work: I-Wei Tseng, https://zenodo.org/records/25175446 (14 December 2026), proves lambda_3 = (T - R)/2 when T + S - 2P <= 2(T - R) (we read the record). The second conjecture, on the Nash threshold, was proved in Lean on 4 December 2026, https://github.com/incrediblecrab/armchair-mathematics (results/prisoners-dilemma-state-cost-threshold), so it is not open. What remains ours: the bound lambda <= (T - R)/n for every non-defection semi-perfect equilibrium, and with it lambda_3 = (T - R)/2 in the rest of the regular regime, T + S - 2P > 2(T - R), for which we found no earlier proof.

# muhammad-joseph-rpd-state-costs (Problem 285, part)

Source: Omar Muhammad and Amrit Mahendra Joseph, "Equilibrium Thresholds in the Repeated Prisoner's Dilemma with State Costs", `arXiv:2611.36033v1` (`cs.GT`, 26 November 2026), Section 5, p. 7.

Status: solved in part (`cs.GT`, Sig 4/5, Edition `v53.221`). Independently audited in `swarm6/gate/muhammad-rpd/GATE.md` (verdict `PASS`, 29 December 2026) and recorded in `verification/ledger/` as `V-11332`. No Lean 4 formalisation yet.

Summary:
- Proves the first conjecture affirmatively and unconditionally: for all Prisoner's Dilemma payoffs `T > R > P > S` with `2R > T + S`, every non-defection semi-perfect equilibrium (SPE) at state cost `lambda > 0` with machine size `n >= 2` satisfies the universal bound `lambda <= (T - R) / n` (without even requiring `2P <= R + S`).
- Consequently, in the regular regime `2P <= R + S` (where `T > R` guarantees `2P <= R + S < T + S`, so `T + S <= 2P` is vacuous), `lambda_3 = lambda_alt = (T - R) / 2`.
- Elementary proof: reduces the eventual joint cycle to a single `n`-cycle on `{(C, D), (D, C)}` with `1 <= c <= d`, builds a cyclic potential `Phi : Z/nZ -> R` maximized at `k^* = i^* + 1`, rules out `w[j^*] = C` at `j^* = off(i^*)` via Lemma 2, and constructs an explicit `(L - 1)`-state Moore machine `M'` merging responses to `i^*` and `j^*`, yielding `s * lambda <= (T - R) / L` and `L * s >= n`.
- Prior literature check: Zenodo `24980910` (Henry Chan Jung, 9 December 2026) reports finite tests and explicitly leaves arbitrary finite machine threshold equalities open.
- Independently verified across 5,000 exact `fractions.Fraction` Moore-machine simulations (seed `20261229`) with 0 failures.

Files:
- `PROOF.md`: complete proof of Theorem 1 (`lambda <= (T - R)/n` and `lambda_3 = lambda_alt`), literature check, and computational verification summary.
