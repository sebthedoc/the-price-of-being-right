# Release Notes: Edition v53.55

- **Date:** 26 December 2026, 14:16:25 UTC (`2026-12-26T14:16:25Z`)
- **Base commit:** `2ef1a1c` (`v53.54`, `main...origin/main`)
- **Toolchain:** Lean `v4.36.0` / Mathlib `v4.36.0`

## What v53.55 publishes

### 1. Three more core monograph theorems in Lean 4.36

Results 2, 6, and 9 now have machine-checked Lean 4.36 core formalizations published under `proofs/lean/core-results/` (bringing the count to 7 of 23 core monograph theorems checked in Lean: 1 in full, 6 core). Each has zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (standard Lean axioms only: `[propext, Classical.choice, Quot.sound]`):

1. **Result 2 (`proofs/lean/core-results/Result2.lean`)**: *Hard to beat and still wrong*.
   - 1,394 lines; 20 `#print axioms` checks; independent statement check: **PASS WITH NOTES**.
   - **Proved in Lean 4:** effective-parts algebra (`invM`, `theta`, `invM_bounds`); closed-form parameter identities (`g(eta + g) = kappa^2`, `v = eta / (eta + g)`, `1 - v = kappa^2 / (eta + g)^2`, `e_0` expressions, `varsigma < g`, `a < e_0 < eta`); cubic factorization and double root at `e_0 = a sqrt(y)`, `J(a) = eta`, `J = eta <-> cubic`, imaginary-axis reality of `J(i omega)` on `C`, unique positive real root `E > 0` for `s > a`, unique `y > 1` for `kappa > 0`, and unique positive root `g` of `g(eta + g) = kappa^2`; curve-level Theorem 4.1(i)-(ii) (`0 < z < 1/m`, non-existence for `2k >= V_0/m`, strict monotonicity and continuity of `zOf m`, limits `z(1+) = 1/m` and `z(inf) = 0`, IVT existence/uniqueness of `y > 1` for `0 < 2k < V_0/m`); Theorem 4.1(iii) exact `3/2^(4/3)` and `27/4` small-rent asymptotic limits; `m -> 1+` recovery of Result 1 (`tendsto_result1_recovery`); and concrete witness (`V_0 = 9/100, m = 10, y = 99`).
   - **Unformalized bridges and notes:** `free_entry_rent_identity` is a definitional rearrangement of `zOf`, and `zOf_eq_rent_balance` verifies algebraic consistency of the solved quadratic root. Outside Lean are continuous-time OU filtering, Wiener spectral factorization, best-reply optimality, and stationary linear equilibria (Lemma 4.2); innovation process and stationary variance balance (Lemma 4.3); complete Bernstein cone invariance and Schauder-Tychonoff fixed-point existence (Lemmas 4.4-4.5); and Schwarz reflection, Liouville growth bound, and global uniqueness/existence of the outer function `E(s)` (Theorem 4.6). The independent statement check was static on an audit host without Lean installed.

2. **Result 6 (`proofs/lean/core-results/Result6.lean`)**: *A gap can be too slow to be worth correcting*.
   - 891 lines; 35 `#print axioms` checks; independent statement check re-verification: **PASS**.
   - **Proved in Lean 4:** variance-share and CRRA parameter algebra; exact square completion for CRRA and CARA drift operators (algebraic core of Lemma A.1); PDE `e^2`-matching and Riccati ODE equivalence; explicit closed-form Riccati solution `riccatiY` and integral `riccatiN` with verified derivatives and bounds; exact cancellation `Ucoeff_mul_vf` (`U * v_f = (Y - 1)/2`); unconditional `worth_strict_bounds` via the Mean Value Theorem and `ceiling_unprofitable` connecting `ceiling nu gamma <= chi` to `1 < exp((gamma - 1)(chi - P(H))H)`; closed-form ceiling `R(1) = nu / (2(1 + sqrt(gamma)))` and strict monotonicity of `R(rho)` on `(0, 1]`; payout-rate exponential identity and bound; short-stay floor and ratio; finite-stay convexity numerator identity, initial slope, and always-on derivative lower bound; flattening quadratic coefficient sign `flat_c_neg`; and concrete numerical witnesses at `nu = 1/5, gamma = 3` (including exact single-share `rho = 72/197`).
   - **Unformalized bridges:** stochastic Ito/Benes/supermartingale duality bridge (Proposition A.1), Gaussian initial-gap expectation, finite-stay monotonicity in `rho` and convergence `P(H, rho) -> R(rho)`, exit-date conditioning and payout-hazard probability arguments (Theorem 4.1(a),(c)), full cutoff supermartingale argument (Lemma A.2), CARA surprise-exit scaling (Proposition 4.3), and bill-only-while-holding lemma (Lemma A.3).

3. **Result 9 (`proofs/lean/core-results/Result9.lean`)**: *It matters when correctors pay*.
   - 588 lines (23.8 KB); 28 `#print axioms` checks; independent statement check: **PASS WITH NOTES**.
   - **Proved in Lean 4:** quadratic Fenchel-Young inequality and equality characterization (unscaled and `T`-scaled); truncated quadratic conjugate properties (nonnegativity, linear bound, dominance by `psi*`, pairwise monotonicity); quadratic band half-width equivalence (`psi*(z) <= k <-> |z| <= sqrt(2k)`), `IsGreatest`, and `IsLeast` duality (plus weak duality for general `psi`); exact AM-GM variational cost limit `min_{T>0} (x^2/(2T) + kT) = sqrt(2k)|x|` for `x != 0`; finite-sum free-entry squeeze (`zero_net_profit_of_free_entry`, `advance_hire_eq_two_k`); `Uniform[-b, b]` density normalization and second moment `b^2/3`; variance ratio `3` and RMS ratio `sqrt(3)` between defined `advanceVar k = 2k` and `onDemandRWVar k = (sqrt(2k))^2/3`; static two-level band disjointness and level identification; mixed-contract algebra for defined `mixedVar k k' = min(2k, 2k'/3)`; quadratic Gibbs derivative identity, unique capacity `T* = varsigma / (2k)`, and volume balance; and exact rational/decimal witnesses for `k = 0.00045`.
   - **Unformalized bridges and notes:** specialized to quadratic trading cost `psi(x) = x^2/2`; closed-form definitions are used for `advanceVar`, `onDemandRWVar`, `mixedVar`, `gibbsEPsiStar`, and `gibbsVarPsiStar`. Outside Lean are Girsanov perturbation and TV convergence (`gl:thm:entry`(i)), monotone convergence `psi*_m -> psi*`, equilibrium derivation of `E[(mu - p)^2] = 2k`, 1D diffusion time-reversal and Gibbs density (`gl:thm:gibbs`), Gaussian moment identities, reflected Brownian motion local time and volume `varsigma/kappa` (`gl:cor:band`), general convex `psi`, dynamic convergence `V -> 0` for two-level values, and equilibrium derivation of mixed contracts (`gl:thm:mix`).

### 2. New verified disagreement #4

- Added **Franz Ostrizek and Elia Sartori (July 2026)**, *The Noise is in the Mind: Existence of Trading Equilibria with Transparent Prices* (working paper, July 2026, 37 PDF pages; earlier CSEF Working Paper No. 730, July 2024, OpenAlex `W7112319345`), **Theorem 1**, p. 11, to `DISAGREEMENTS.md` and `docs/disagreements.html` in the uniform `(a)-(e)` format.
- Published the Lean 4.36 counterexample file at `proofs/disagreements/ostrizek-2026-existence-transparent-prices/Main.lean` (SHA-256: `2e7913ce078558cf08d422ba669526d922e8640056439a7cf74043f5d442f62a`), proving `counterexample_theorem1_part2a` (`linearWitness`) and `counterexample_theorem1_part1` (`nonlinearWitness`) with standard axioms only (`[propext, Classical.choice, Quot.sound]`).
- Independent statement check: `VERDICT: YES`. Prior-correction search: `VERDICT: YES`. No author has been contacted.
- Note: the companion script `verify_counterexamples.py` in the research folder used an earlier parameter set and was intentionally omitted from the public repository.

## Website updates

- Added `.rbadge-lean-core` badges and honest Lean/bridge callout blocks on `docs/results/result-2-hard-to-beat-still-wrong.html`, `docs/results/result-6-gap-too-slow-to-correct.html`, and `docs/results/result-9-when-correctors-pay.html`.
- Updated `docs/our-results.html` cards `#card-2`, `#card-6`, and `#card-9`, and updated the verification summary bar (`Lean checked in full: 1`, `Lean core checked: 6`, `Ledger verified: 9`, `Paper proof: 6`, `Refuted on data: 1`; sum = 23).
- Updated `docs/history.html`, `docs/index.html`, and `README.md` to Edition `v53.55`.
