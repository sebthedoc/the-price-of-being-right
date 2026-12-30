> Priority note (30 December 2026). Answered earlier by others: Michael Hamor, https://github.com/michaelhamor/ternary-legendre-pair-38 (27 November 2026; https://doi.org/10.5281/zenodo.24593589), gives a ternary Legendre pair of length 38 with independent verifications and a census of five inequivalent pairs. Our result (29 December 2026) came later. The Lean file here checks our pair. The conjecture for every admissible length is not settled by either.

# Problem 286: kotsireas-liu-winterhof-ternary-legendre-pairs

Source: Ilias S. Kotsireas, Huaning Liu, and Arne Winterhof, "k-ary Legendre pairs", `arXiv:2611.31067v1` (`math.CO`, 23 November 2026), Conjecture 10, p. 13.

Status: part (length `l = 38` resolved; general Conjecture 10 for all `l == -1 (mod 3)` remains open, starting with `l = 47, 50, ...`).

Prior credit: Zenodo record `10.5281/zenodo.24526883` (E.-J. Moreno-Mejia and H. Jimenez-Hernandez, 25 November 2026) resolves lengths `35, 41, 44`; length `38` is not covered there.

Files:
- `PROOF.md`: witness, exact algebraic properties, discovery method, verification summary, and open status.
- `Tlp38.lean`: pure Lean 4 kernel-verified proof of the length-38 TLP (`tlp38_verified`, sha256 `e90d0407a87a8fecc3922395cdf93f401ab49377a85df5a4a67ea1148f2c921d`, zero `sorry`/`native_decide`/extra axioms).
- `gate_verify_tlp38.py`: zero-floating-point gate verifier in `Z[xi_6]` checking the TLP and all 6,084 entries of `H H* = 78 I_78` for the explicit `BH(6, 78)` matrix.
- `verify_tlp38.py`: author verifier with exact `Z[xi_3]` check and floating-point PSD cross-check.
- `mitm_u19_v2.c`: Galois-canonicalized 2-compression meet-in-the-middle solver that found the length-38 witness in `164.29 s` on one M4 core.

Gate audit: `swarm6/gate/kotsireas-tlp/GATE.md` (verdict `PASS`, 29 December 2026). Ledger ID: `V-11333`.
