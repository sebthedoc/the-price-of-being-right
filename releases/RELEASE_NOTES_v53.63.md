# Release Notes: Edition v53.63

**Date:** 26 December 2026, 14:47:41 UTC
**Previous edition:** v53.62 (`0522c22`)

## Summary

Edition v53.63 publishes **Empirical Wave 2** (source commit `b07e69066`) on `docs/empirical.html#prereg-2026-wave2`, with concise update notes and links in `docs/test-it.html` and `EMPIRICAL_TESTS.md`. The frozen pre-registration file `PRE_REG_WAVE2.md` (SHA-256 `6920d6b1a05fa59958257bd91b62c127df62ec6a9a75cb73eb54119323522b28`, committed at `7a437a9aa`) was frozen before any Wave 2 dataset was downloaded. No raw datasets are committed to this public repository.

`docs/our-results.html`, `docs/results/*.html` (23/23 Lean 4.36 checked), and `docs/disagreements.html` (8 published disagreements) remain untouched.

### 1. Test 3A: Binance perpetual mark vs spot + 8h funding

- **Sample:** 20 liquid pairs (`BTC` through `FIL`), 4,321 aligned hourly bars (2026-06-29 to 2026-12-26), chronological 50/50 split at 2026-09-27 (OOS = 2,161 hours; 540 funding epochs/pair, 5,400 OOS epochs; mean `|B|` = 5.88 bps; mean 8h funding = 0.16 bps).
- **T3-P1 (funding-basis pass-through, pass):** `beta_F = +1.272 bps / (bp/8h)` (NW SE `0.108`, `t = +11.80`, within corr `+0.272`).
- **T3-P2 (fixed-speed closing `beta_size < 0.5`, fail):** `beta_size = 1.137` (boot SE `0.227`, 95% CI `[0.688, 1.581]`, 2.8 SE above `0.5`; `n = 1,063` outside `c_0 = 15 bps`). Fifth independent refutation.
- **T3-P3 (lagged `t+1` basis bound `<= 0.45 sigma`, w/ funding, pass):** `n = 422` trades, `net = -5.09 bps` (funding `+0.63 bps`), `25.8%` profitable, `ann/sigma = -27.50` (NW SE `3.91`).

### 2. Test 3B: FRED daily macro, credit, and volatility regimes

- **Sample:** `VIXCLS`, `BAMLH0A0HYM2`, `BAMLC0A0CM`, `T10Y2Y`, `SOFR`, `DTB3`. Common `VIX`/`HY`/`IG` overlap: 773 trading days (2023-12-26 to 2026-12-23), split at 2025-06-26 (OOS = 387 days; frozen IS cutoff `VIX Q75 = 19.1625`).
- **T3-P4 (stress vs calm, pass):** Stress (`n = 94`) minus calm (`n = 292`): `dHY_OAS = +0.368%` (3.229% vs 2.861%, block SE `0.085%`, `t = +4.35`), `dVol = +2.44 bps` (7.70 vs 5.25 bps, block SE `0.89 bps`), `dtheta = -0.0031` (0.0108 vs 0.0140, block SE `0.0426`). Note: spread level and volatility are strong; daily reversion-speed difference has the predicted sign with a wide SE.

### 3. Test 4: 5-minute Binance-Coinbase spot

- **Sample:** 20 liquid pairs, 4,003 aligned 5-minute bars (2026-12-12T14:30Z to 2026-12-26T14:30Z), split at 2026-12-19T13:15Z (OOS = 2,002 bars; `c_0 = 20 bps`, `n = 434` outside the band; cross-asset median basis removed each bar).
- **T4-P1 (lagged `t+1` bound `<= 0.45 sigma`, pass):** 92.15% of `>20 bps` gaps vanish in one 5-minute bar (`persistence = 7.85%`). `n = 331` trades, `net_lag = -11.58 bps` (NW SE `0.78`, `14.2%` profitable, `ann/sigma = -183.83`, SE `14.67`), vs `+12.12 bps` same-bar. Confirms Test 1's same-bar artifact.
- **T4-P2 (fixed-speed closing `beta_size < 0.5`, fail):** `beta_size = 1.072` (boot SE `0.128`, 4.45 SE above `0.5`). Fourth independent refutation.
- **T4-P3 (volume and local volatility, descriptive):** `dtheta_vol = +0.0022` (`0.8591` vs `0.8569`); `dtheta_loc_sigma = +0.0560` (`0.8640` vs `0.8080`).
- **T4-P4 (cross-asset risk scaling `beta_sigma ~ 1.0`, pass, shared with linear OU):** `beta_sigma = 0.981` (SE `0.034`, `n = 20`).

### 4. Multi-core stress tests

- **10,000-panel Monte Carlo power and bias suite (M1PRO16, 10 cores, 46.95 s):** 2,000 panels per DGP (`T = 2,160`, `N = 20`, `c_0 = 0.002`). `linear_ou`: `1.0070 +/- 0.1189` (`P(>0.5) = 1.0000`); `fixed_bang_bang`: `0.0106 +/- 0.1412` (`P(>0.5) = 0.0000`, `P(<0.5) = 1.0000`); `threshold_ou`: `1.0007 +/- 0.0576` (`dtheta = +0.4501`); `ou_plus_bounce`: `1.0010 +/- 0.0563` (`dtheta = -0.0006`, `same_bar = +10.69 bps -> lag1 = +2.72 bps`); `random_walk_null` (`n = 1,752` valid): `0.2427 +/- 2.0854` (`same_bar = +0.0006 -> lag1 = +0.0006 bps`).
- **14,958-draw moving-block bootstrap and 20-asset LOO jackknife (M5, 18 cores, 4.39 s):** On Wave 1 Binance-Coinbase 1h OOS (`T_oos = 2,154`, `N = 20`), `block_12h` (`0.9276 +/- 0.0749`), `block_24h` (`0.9273 +/- 0.0738`), and `block_48h` (`0.9302 +/- 0.0736`) all give `P(beta_size < 0.5) = 0.00000`. LOO jackknife spans `[0.804, 1.002]` (`std = 0.034`, min dropping `APT`, max dropping `ATOM`).

## Five-for-five convergence on proportional closing (`beta_size ~ 1.0`)

| Market / Dataset | Frequency | `beta_size +/- SE` | Verdict vs `< 0.5` |
|---|---|---|---|
| Closed-end funds (`V-00044`, prior) | Monthly / Annual | `1.41 +/- 0.16` | `fail` |
| Binance-Coinbase spot (Wave 1) | 1h | `0.926 +/- 0.073` | `fail` (`0 / 14,958` boot draws `< 0.5`) |
| Coinbase-Kraken spot (Wave 1) | 1h | `1.074 +/- 0.136` | `fail` |
| Binance-Coinbase spot (Wave 2 Test 4) | 5m | `1.072 +/- 0.128` | `fail` |
| Binance perp-spot basis (Wave 2 Test 3A) | 1h | `1.137 +/- 0.227` | `fail` |

## Website updates

- Added `#prereg-2026-wave2` section directly below `#prereg-2026` on `docs/empirical.html` (footer updated to `v53.63`).
- Added Wave 2 summary notes and anchor links to `docs/test-it.html` (footer updated to `v53.63`) and `EMPIRICAL_TESTS.md`.
- Updated edition/version references and changelog entries in `README.md`, `docs/index.html`, and `docs/history.html`.
- Left `docs/our-results.html`, `docs/results/*.html`, and `docs/disagreements.html` untouched.
