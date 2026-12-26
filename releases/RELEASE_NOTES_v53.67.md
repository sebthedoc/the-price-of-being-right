# Edition v53.67: Open-questions sync (T2-02 and T1-3)

Published 26 December 2026, 15:01:00 UTC (building on Edition v53.66, commit `fd382f1`).

## What changed

- **T2-02 (De Meyer and Fournier, 2017):** Updated in `OPEN_QUESTIONS.md` and `docs/open-questions.html` to reflect Edition v53.66. Q1 is now solved and verified in Lean 4.36 (`proofs/open-problems-solved/demeyer-fournier-2017-risk-averse-cmmv-all-equilibria/Q1Complete.lean`, 15/15 standard axioms, zero `sorry` or `native_decide`; linked as Problem 196, Part). Only Q2 (general price-based mechanisms) remains open.
- **T1-3 (Lean 4 formalization of the 23 main results):** Updated in `OPEN_QUESTIONS.md` and `docs/open-questions.html` to reflect Edition v53.65: all 23 main results now have Lean 4.36-checked math (1 full: Result 4; 21 core-checked with documented unformalized bridges; 1 core-checked mathematically and refuted on data: Result 8), while the remaining continuous-time, PDE, and measure-theoretic bridges remain open.
- **Site & docs:** Updated timestamps and edition markers across `OPEN_QUESTIONS.md`, `docs/open-questions.html`, `docs/history.html`, `docs/index.html`, and `README.md`.

No other Tier 1 or Tier 2 entries matched solved folders in `proofs/open-problems-solved/` (`dindo-massari`, `lauermann`, and `sancetta` were already absent from the open-questions list).

All proofs were found, written, and checked by AI systems; no independent human referee has examined them.
