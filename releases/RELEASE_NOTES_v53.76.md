# Release Notes: Edition v53.76

**Date:** 26 December 2026, 16:57:33 UTC  
**Previous edition:** `v53.75` (`d623fb7`)  
**Solved open problems total:** **199 entries = 197 solved (145 whole, 52 part) + 2 earlier**

## Summary

Adds three new partial solved open problems (#208, #209, #210), each cleared by both independent gates in `wave219-gates/` with `SECOND_SEARCH = YES`:

- **Problem 208 (Part): Halpern, Kehne and Tucker-Foltz (2022)**, `arXiv:2106.13882v2` (IJCAI 2022, DOI `10.24963/ijcai.2022/45`), Section 3.2, Conjecture 3.2 (`29/168`).
  - `proofs/open-problems-solved/disclosure-full-k1/Main.lean` (from `FullK1.lean`, commit `8d8d72415`, `STATEMENT_CHECK = YES | part`, 14/14 std axioms): complete unrestricted one-sided `k x 1` theorem `<= 29/168 - 1/(168 * 8^(m-1))` iff dyadic Zeno.
  - Companion `proofs/open-problems-solved/disclosure-full-k1/FullK2.lean` (commit `b67c125e6`, `STATEMENT_CHECK = PARTIAL | part`, 14/14 std axioms): complete unrestricted `2 x 2 <= 11/64`; `k x 2 < 29/168` remains partial in Lean.
  - Page: [`docs/solved/disclosure-full-k1.html`](https://sebthedoc.github.io/the-price-of-being-right/solved/disclosure-full-k1.html) (syncs `T2-40`).
- **Problem 209 (Part): Anderson and Holmberg (2023/2024)**, EPRG WP 2310 / CWPE 2339 / IFN WP 1460 (`10.17863/CAM.105498`), Section 2.4, p. 10.
  - `proofs/open-problems-solved/affiliated-3x3/Main.lean` (from `Aff3x3.lean`, commit `a4ca8b12d`, `STATEMENT_CHECK = PARTIAL | part`, 17/17 std axioms): `2 x m` symmetric pure BNE uniqueness with asymmetric `2 x 3` pair, weakly increasing `n = 3, m = 2` continuum `b_1 in [361/77, 491/103]` (`exVal3b2s = (1, 1, 3, 5)`, flat tie essential to evade `n3_m2_no_inc_sym_bne_of_r_lt_half`), and sharp `r = 1/2` non-existence threshold for strictly increasing values.
  - Page: [`docs/solved/affiliated-3x3.html`](https://sebthedoc.github.io/the-price-of-being-right/solved/affiliated-3x3.html) (syncs `T2-29`).
- **Problem 210 (Part): Luo and Wolitzky (2026)**, `arXiv:2611.25280v2`, Section 5.
  - `proofs/open-problems-solved/luo-wolitzky-full/Main.lean` (from `FullN2N3.lean`, commit `05b2fe877`, `STATEMENT_CHECK = PARTIAL | part`, 32/32 std axioms): core real-valued Bayesian and IC inequalities for generic `N = 2, |S| = 3`, arbitrary-`N` unanimity cascades, and `N = 3` non-unanimity deviation-profit inequality (minor `d = 2` vs `d = 3` delay-exponent slip noted honestly; existential threshold and `delta = 999/1000` witness still hold for `d = 3`).
  - Page: [`docs/solved/luo-wolitzky-full.html`](https://sebthedoc.github.io/the-price-of-being-right/solved/luo-wolitzky-full.html) (syncs `T2-46`).
