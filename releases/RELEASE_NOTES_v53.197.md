# Edition v53.197

Date: 29 December 2026, 17:32 UTC.

## Summary

Problem 259 (Thirumulanathan D 2026, arXiv:2608.22371v1, J. Math. Econ. 127; status remains `part`): added `Thirumulanathan.lean` (sha256 `2c1ae8a45c642ec91ceb63bfb84c8e3dd7cdfb05b918d0112f7455e4326a538a`, 238 lines) and `axioms.txt`.

Compilation via `wave216-open-problem/lean_slot.sh` exited 0 with zero forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`). All 11 `#print axioms` checks (`revGain_eq_branches`, `revGain_ge_quarter_eps`, `exists_eps_revGain_pos`, `revGain_eventually_pos`, `revGain_instance_3_10_exact`, `revGain_instance_3_10_pos`, `threshold_iff`, `case2a_threshold_ineq`, `case2a_threshold_sharp`, `unif_threshold_eq_three`, `case2a_unif_three_suffices`) depend strictly on `[propext, Classical.choice, Quot.sound]`. Note: `revGain_factor` and `revGain_instance_3_10_bound` do not carry `#print axioms` lines in the file; both reside in the same clean file with no forbidden tokens.

The Lean file formalizes the self-contained algebraic and threshold inequalities only:
- Necessity counterexample polynomial: exact equality `gainBranch1 + gainBranch2 = revGain`, exact evaluation `39899/960000` at `c_2 = 3, c_3 = 10, eps = 1/20`, and strict positivity for all `c_2 >= 2, c_3 >= 0` with `0 < eps < 1/2`.
- Case 2a sharp threshold `1 / (P g)`: recovering `c_3 >= 3` at `P_12(Z_12) = 1/3, g_3(0) = 1`.

DDT Theorem 1, measure-theoretic integration, convexity arguments, and Case 2b (`0 < P_12(R_0) < 1/3`) remain analytic.

## Counts

Open problems solved: 249 (190 in full, 59 in part). Unchanged from v53.196.

## Verification

- Gate report: `swarm6/gate/thirumulanathan-3item/GATE-LEAN.md` (verdict PASS).
- Ledger record: `V-11308` (`thirumulanathan-three-item-reduction-lean`, `kind: "lean"`, `verdict: "pass"`).
- No GitHub release, tag, Zenodo archive, arXiv upload, or DOI created in this edition.
