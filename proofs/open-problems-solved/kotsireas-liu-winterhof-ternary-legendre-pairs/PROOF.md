> Priority note (30 December 2026). Answered earlier by others: Michael Hamor, https://github.com/michaelhamor/ternary-legendre-pair-38 (27 November 2026; https://doi.org/10.5281/zenodo.24593589), gives a ternary Legendre pair of length 38 with independent verifications and a census of five inequivalent pairs. Our result (29 December 2026) came later. The Lean file here checks our pair. The conjecture for every admissible length is not settled by either.

# Ternary Legendre pair of length 38 and BH(6, 78)

Source: Ilias S. Kotsireas, Huaning Liu, and Arne Winterhof, "k-ary Legendre pairs", `arXiv:2611.31067v1` (`math.CO`, 23 November 2026), Conjecture 10, p. 13.

Status: partial resolution (length `l = 38` resolved with an explicit witness, exact algebraic check, and pure Lean 4 formalisation; general Conjecture 10 for all admissible lengths `l == -1 (mod 3)` remains open, with smallest remaining open length `l = 47`).

## 1. Problem statement and prior status

Following Section 1 and Section 4 of `arXiv:2611.31067v1`, a sequence `C = [c_0, ..., c_{l-1}]` over `{1, xi_3, xi_3^2}` (with `xi_3 = exp(2 pi i / 3)`) is encoded as an exponent word `[r_0, ..., r_{l-1}]` over `{0, 1, 2}` via `c_j = xi_3^{r_j}`. The periodic autocorrelation function is

`PAF(C, s) = sum_{j=0}^{l-1} c_j * conj(c_{(j + s) mod l})`.

A pair `(A, B)` of length `l` is a ternary Legendre pair (TLP) if

`PAF(A, s) + PAF(B, s) = -2` for all `1 <= s <= l - 1`.

By Theorem 1 (p. 2), a ternary Legendre pair of length `l >= 2` can exist only when `l == -1 (mod 3)`. Conjecture 10 (p. 13) asserts that ternary Legendre pairs exist for every admissible length `l == -1 (mod 3)`. The paper resolves all admissible lengths `l <= 32`, leaving `l = 35` and `l = 38` as the smallest open cases.

Prior external status as of 29 December 2026: Zenodo record `10.5281/zenodo.24526883` ("Code and data for Ternary Legendre pairs of lengths 35, 41 and 44", E.-J. Moreno-Mejia and H. Jimenez-Hernandez, created 25 November 2026) covers lengths `35, 41, 44`, and does not cover length `38`. No prior publication of a length-38 ternary Legendre pair or `BH(6, 78)` matrix was found in arXiv, Zenodo, the Palomar Registry, or web searches.

## 2. Explicit witness for l = 38

As compact exponent words over `{0, 1, 2}`:

```text
A = 11222112120002202101022110010212021001
B = 11101120001201220202220201011021120221
```

As explicit lists:

```text
A = [1, 1, 2, 2, 2, 1, 1, 2, 1, 2, 0, 0, 0, 2, 2, 0, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1]
B = [1, 1, 1, 0, 1, 1, 2, 0, 0, 0, 1, 2, 0, 1, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 1, 0, 1, 1, 0, 2, 1, 1, 2, 0, 2, 2, 1]
```

## 3. Exact properties proved

1. Lengths and alphabet: `len(A) = len(B) = 38`, with every entry in `{0, 1, 2}`.
2. Compositions and normalization (Theorem 4): both `A` and `B` have symbol counts `(12, 13, 13)` over `(0, 1, 2)`, giving exact sums `sum(A) = sum(B) = -1` in `Z[xi_3]`.
3. Periodic autocorrelation (Section 1, eq. (1)): let `N_r(s)` count indices `j` in `0..37` where `(r_j^A - r_{(j+s) mod 38}^A) mod 3 = r` plus those where `(r_j^B - r_{(j+s) mod 38}^B) mod 3 = r`. For every lag `s = 1..37`, `(N_0(s), N_1(s), N_2(s)) = (24, 26, 26)` and therefore `PAF(A, s) + PAF(B, s) = -2` identically in `Z[xi_3]` (and independently in `Z[xi_6]`). At lag `s = 0`, `PAF(A, 0) + PAF(B, 0) = 76`.
4. Half-frequency class (Theorem 8): for both `A` and `B`, even-index counts are `[8, 6, 5]`, odd-index counts are `[4, 7, 8]`, `d = [4, -1, -3]`, `Q_A = Q_B = 13`, and `PSD(A, 19) = PSD(B, 19) = 39`, so `Q_A + Q_B = 26` and `PSD(A, 19) + PSD(B, 19) = 78`.
5. Explicit Butson-Hadamard matrix `BH(6, 78)` (Theorem 5 Part I and Corollary 6, pp. 7-8): applying the paper's construction with `p = 3`, `l = 38`, `z = 1`, `w = xi_6^{-1}`, top-left block `[[z, w], [conj(w), -conj(z)]]`, top-right block `[[1...1, 1...1], [xi_6...xi_6, -xi_6...-xi_6]]`, bottom-left block `[[1, conj(xi_6)], ..., [1, -conj(xi_6)]]`, and bottom-right block `[[C(A), C(B)], [C(conj(B))^T, -C(conj(A))^T]]` produces an explicit order-78 matrix `H` with entries in `{xi_6^0, ..., xi_6^5}` satisfying `H H* = 78 I_78` exactly across all `78 x 78 = 6,084` entries in `Z[xi_6]`.

## 4. Discovery method

The solver `mitm_u19_v2.c` used two-stage compression-decompression with a Galois-canonicalized meet-in-the-middle hash join:

1. For even length `l = 2m` (`m = 19`), compress each balanced candidate sequence `C` to `U_j = c_j + c_{j+m}` and `D_j = c_j - c_{j+m}`. Then `PAF(A, s) + PAF(B, s) = -2` splits into `PAF(U_A, s) + PAF(U_B, s) = -4`, `NPAF(D_A, s) + NPAF(D_B, s) = 0` for `1 <= s <= m - 1`, and `same_A + same_B = (l - 2)/3 = 12`.
2. Generate random balanced sequences with fixed `same_C = 6`, filter by `PSD(U, k) <= 78` for `1 <= k <= 9`, canonicalize `PAF(U, s)` under the Galois multiplier group `Z_19^*` (order 18), and store packed length-19 `U` vectors in a `2^27`-slot hash table (2 GB).
3. On each Stage-1 collision, perform an exact meet-in-the-middle lift over sign flips of `D_A` and `D_B` (filtered by Theorem 8 Eisenstein norms `3 Q_C` in `{3, 21, 39, 57, 75}`) checking `NPAF(D_A, s) + NPAF(D_B, s) = 0`.

On one M4 core (seed 777), `mitm_u19_v2.c` found the length-38 pair in `164.29 s` (`1,606,226,430` generated, `63,869,017` inserted, `1,006` Stage-1 hits).

## 5. Verification

- Lean 4 kernel proof (`Tlp38.lean`, sha256 `e90d0407a87a8fecc3922395cdf93f401ab49377a85df5a4a67ea1148f2c921d`): pure Lean 4, zero `sorry`, zero `admit`, zero `native_decide`, zero extra axioms; exits 0 in `4.965 s` and proves `seqA.length = 38`, `seqB.length = 38`, all entries `< 3`, compositions `(12, 13, 13)`, `(diffCount s 0, diffCount s 1, diffCount s 2) = (24, 26, 26)`, and `pafSum s = (-2, 0)` for all `s = 1..37` (`tlp38_verified`).
- Exact gate verifier (`gate_verify_tlp38.py`, sha256 `dd8b90916e933d650323737af3fdcbb0064e59ba8275fbdd1a7b6dc3b3d2b660`): zero-floating-point arithmetic in `Z[xi_6]`, verifying witness identity, compositions, autocorrelations, Theorem 8 half-frequency values, and `H H* = 78 I_78` across all 6,084 entries of the explicit `BH(6, 78)` matrix.
- Author verifier (`verify_tlp38.py`, sha256 `d46446a4c783c7712d1414250e6f8f7bbb58c5625ba77f9bd9961df2297118af`): independent check including floating-point PSD cross-check (`max |PSD(A, s) + PSD(B, s) - 78| = 7.532e-13`).
- Search benchmarks and runtime logs of `mitm_u19_v2.c` were not re-run in the gate audit because they are not required to certify the explicit witness.

## 6. What remains open

Conjecture 10 of `arXiv:2611.31067v1` remains open in general for all admissible lengths `l == -1 (mod 3)`. Combining `l <= 32` (`arXiv:2611.31067v1`), `l in {35, 41, 44}` (Zenodo `24526883`), and `l = 38` (this entry), the smallest remaining open admissible lengths are `l = 47` (odd) and `l = 50` (even).
