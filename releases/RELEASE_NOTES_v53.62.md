# Release Notes: Edition v53.62

**Date:** 26 December 2026, 14:45:57 UTC
**Previous edition:** v53.61 (`5722b69`)

## Summary

Edition v53.62 publishes **three new Lean 4.36-checked disagreements** (Entries 6, 7, and 8) on `DISAGREEMENTS.md` and `docs/disagreements.html`, bringing the live disagreements register up to date with every `STATE: ready` entry in `wave217-theorem-audit/LEDGER.md` (5 of 5 ready wave-217 entries now live alongside Entries 1-3). All 23 main results (`docs/our-results.html` and `docs/results/*.html`, 23/23 Lean 4.36 checked) remain untouched. Zero authors were contacted.

### 1. Disagreement #6: `kyle-meets-friedman-2025`

- **Source:** Hongjun Yan, Liyan Yang, Xueyong Zhang, and Deqing Zhou (2025), *Kyle Meets Friedman: Informed Trading When Anticipating Future Information* (working paper, 4 March 2025; SSRN `10.2139/ssrn.4737312` and `10.2139/ssrn.5042739`), **Proposition 6**, printed p. 27 (PDF p. 29).
- **Lean file:** `proofs/disagreements/kyle-meets-friedman-2025/Main.lean` (282 lines, SHA-256: `c268241d306ca4b3f7fc29ef70ad0fc9e68a1c17067d0faa15b6b23367711556`).
- **Verification:** Lean 4.36.0 / Mathlib exit code 0, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`; `STATEMENT_CHECK.md` (`86d36da21`): `VERDICT: YES`; `SECOND_SEARCH.md` (`f4a75d9c5`, 1,639/1,639 DataCite depositor records scanned): `VERDICT: YES`; ready commit `03b44755a`.
- **What is shown:** Three related failures occur when disclosure noise is positive (`sigma_eps^2 > 0`): (1) condition (52) is not sufficient for `sigma_z1^2 > 0` even under (53) (`N = 2`, `sigma_F1^2 = 1`, `sigma_F2^2 = 1/5` gives `sigma_z1^2 = -1/70 < 0`); (2) (53)'s first-order condition inverts `rho` vs `1/rho` and violates Theorem 5 equations (48)-(49) (`N = 2`, `sigma_F1^2 = 1`, `sigma_F2^2 = 0` and all small `sigma_F2^2 in (0, 1/6)`); and (3) commitment value is strictly positive (`sqrt(7)/(2 sqrt(3)) > 2/sqrt(7)`).

### 2. Disagreement #7: `lauzier-lin-wang-2025-risk-sharing`

- **Source:** Jean-Gabriel Lauzier, Liyuan Lin, and Ruodu Wang (2025/2026), *Risk sharing, measuring variability, and distortion riskmetrics*, `arXiv:2302.04034v2` (10 September 2025; *Mathematical Finance* 36(2), 330-351, 2026, `doi:10.1111/mafi.70007`), **Theorem 4(ii)** (pp. 21-22) and **Theorem 3** uniqueness equivalence forward direction (p. 18).
- **Lean file:** `proofs/disagreements/lauzier-lin-wang-2025-risk-sharing/Main.lean` (278 lines, SHA-256: `0139bc5d2cced3db38d7aba56dc819328afe2c47192612736a12dc8a8f8e6f69`).
- **Verification:** Lean 4.36.0 / Mathlib exit code 0, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`; `STATEMENT_CHECK.md` (`8da315ec9`, `257e01d41`): `VERDICT: YES`; `SECOND_SEARCH.md` (`838db9478`, latest `b47318ea6`, 18/18 Semantic Scholar cites inspected): `VERDICT: YES`.
- **What is shown:** For Theorem 4(ii), `X` uniform on `{0, 1, 2, 3, 4}` with `alpha_1 = 1/5` and `h_2(t) = min(3t, 1 - t)` has unique median `c = 2` giving risk vector `(0, 4/5)`, strictly Pareto dominated by shift `c' = 3` giving `(0, 3/5)`. For Theorem 3, `X` uniform on `{0, 1}` with `h_1(t) = 2 min(t, 1 - t)` and `h_2(t) = min(t, 1 - t)` has a unique sum-optimal allocation up to constant shifts (`theta = 0`), yet `|M_1| = 2 != 1` at `x = 1` (`P(X > 1) = 0`). Note: Wiley article page (`10.1111/mafi.70007`) returned HTTP 403 (Cloudflare); verbatim diff against the journal PDF was not performed.

### 3. Disagreement #8: `kadan-manela-2026-value-info`

- **Source:** Ohad Kadan and Asaf Manela (2026), *The Value of Information: A Puzzle*, `arXiv:2605.11180v2` (30 August 2026; SSRN `10.2139/ssrn.6242398`), Section 4.2.14, **equation (23) to equation (24)** and **equation (24)**, printed p. 50 (PDF p. 51).
- **Lean file:** `proofs/disagreements/kadan-manela-2026-value-info/Main.lean` (120 lines, SHA-256: `fc94d60526bbcc709f65ceb33422641f17b9ffa95af86351fde10662df063398`).
- **Verification:** Lean 4.36.0 / Mathlib exit code 0, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`; `STATEMENT_CHECK.md` (`e0cd153e3`): `VERDICT: YES`; `SECOND_SEARCH.md` (`7d70e672a`, latest `628303270`): `VERDICT: YES`; ready commit `0d4782cbe`.
- **What is shown:** Passing from eq. (23) to eq. (24) replaces `int_0^T sigma(g_t) dt` with `sigma(int_0^T g_t dt)`, reversing Minkowski's inequality. Without a martingale assumption on `M_t`, eq. (24) fails strictly: the discrete two-state, two-period Lean witness gives `Omega = 1`, `sigma(Omega) = 0`, `Omega^M = 5/4 > 1` (and `9/8 > 1` for strict `E[M_t] < 1`), complemented by a continuous-time log-normal Ornstein-Uhlenbeck Ito process example verified in `verify.py` (`Omega^M = 1.0642389404 > 1`).

## Website updates

- Added Entries 6, 7, and 8 in `(a)-(e)` format to `DISAGREEMENTS.md` and `docs/disagreements.html` (footer updated to `v53.62`).
- Copied all three verified Lean 4.36 proof files to `proofs/disagreements/<slug>/Main.lean` (680 lines total).
- Updated edition/version references and changelog entries in `README.md`, `docs/index.html`, and `docs/history.html`.
- Left `docs/our-results.html` and `docs/results/*.html` untouched (23/23 main results Lean 4.36 checked).
