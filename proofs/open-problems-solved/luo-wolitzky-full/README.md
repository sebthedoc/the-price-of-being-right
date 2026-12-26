# Problem 210 (Part): Luo and Wolitzky (2026), Section 5 correlation-free pure PBE (`N = 2, |S| = 3`) and arbitrary-`N` unanimity cascade

- **Paper:** D. Luo and A. Wolitzky (2026), *Folk Theorems for Social Learning*, `arXiv:2611.25280v2` (`econ.TH`, DOI `10.48550/arXiv.2611.25280`), Section 5.
- **Status:** Part (cleared both independent gates: `SECOND_SEARCH = YES` with 0 citations across Semantic Scholar, OpenCitations, and OpenAlex, `STATEMENT_CHECK = PARTIAL | part`).
- **Edition:** `v53.76` (26 December 2026).

## File

- [`Main.lean`](Main.lean) (from `FullN2N3.lean`, commit `05b2fe877`, 1,177 lines, 53,375 bytes, Lean 4.36.0 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 32/32 theorems strictly `[propext, Classical.choice, Quot.sound]`).

## Main results

1. **General `N = 2`, `|Theta| = |A| = 2`, `|S| = 3` strict-MLRP algebraic core (`BinarySignalGame`, `theorem1_n2_classification`):** For any full-support `f0, f1 : Fin 3 -> R` summing to `1`, prior `p0 in (0, 1)`, `r > 0`, strict MLRP `l_0 < l_1 < l_2`, uninformative myopic play `l_2 < r_tilde`, and generic `r_tilde` outside `{l_1^2, l_1*l_2, l_2^2}`, proves pooled-signal optimality `expectedPayoff act = VStar2`, stage-difference signs, positive value-of-information gains, and constructive `delta_bar in (0, 1)` thresholds.
2. **Arbitrary `N >= 2` unanimity cascade (`theorem2_unanimity_cascade`):** For all `N >= 2` and `s* in {1, 2}` satisfying `l(s*)^N > r_tilde > max(l_2^(N-1), l(sPrev)*l_2^(N-1))`, proves positive stage costs and continuation gains, `s* - 1` deterrence, player-`N` myopic separation, and simultaneous `delta_bar in (0, 1)` existence.
3. **`N = 3` non-unanimity obstruction (`prop3_general_deviation_profit`):** Proves `cost0 > 0`, `gain0 > 0`, and `exists delta_bar in (0, 1)` such that player 1 type `s_1 = 0` strictly profits from deviating whenever `l_2 < r_tilde` and `l_0 * l_2^2 > r_tilde`, alongside exact rational witness checks in Section 4.

## Honest caveats

- **Delay-exponent slip in `prop3_general_deviation_profit`:** In a 3-round sequential cascade (`P_1` at `t = 0`, `P_2` at `t = 1`, `P_3` at `t = 2`), continuation gain from `(s_2, s_3) = (2, 2)` starts at `t = 3` (delay `d = 3`), whereas the Lean theorem uses `d = 2`. Qualitatively `exists delta_bar in (0, 1)` and the witness inequality at `delta = 999/1000` still hold for `d = 3`, since `(999/1000)^3 * (1/98) - (1/1000) * (29/3) > 0`.
- Does not formalize repeated-game PBE objects (histories, strategies, beliefs, sequential rationality, off-path beliefs, discounted average payoffs); `theorem1_n2_classification` omits `p2_ic` and `p1_no_dev` from its own conclusion (they exist as separate declarations above it).
- Excludes boundary cases `r_tilde in {l_1^2, l_1*l_2, l_2^2}` and informative myopic play `l_2 >= r_tilde`.
- Does not define `V*_N` or prove attainment or joint-limit scaling rates (`delta(N) -> 1`) for general `N`.
- Section 4 rational witnesses are disconnected hardcoded `norm_num` inequalities (not instantiations of `BinarySignalGame` or `prop3_general_deviation_profit`).
- Does not address general finite `|Theta|, |A|, |S|` or non-unanimity fixed `N >= 3` with `|S| = 3`.
