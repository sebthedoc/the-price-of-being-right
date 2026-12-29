# Release Notes: v53.196

Date: 29 December 2026, 17:26 UTC

Edition v53.196 adds Problem 263 (part-solved; Burlacu, Hager, and Hildebrand 2026, arXiv:2604.04026v1, Section 6.2, Conjecture 6.1, p. 32).

## What changed

- Added [`proofs/open-problems-solved/burlacu-hager-hildebrand-continuous-triangulation-xy/`](../proofs/open-problems-solved/burlacu-hager-hildebrand-continuous-triangulation-xy/) with `BhhXy.lean`, `PROOF.md`, `README.md`, and `axioms.txt`.
- Verified in Lean 4 (`BhhXy.lean`, sha256 `5ca0e050dc06010687672532791ebe2a7738fcbaafc831a08fb2755eaeff6d9d`, exit 0, all 11 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):
  - Proposition 1 (Remark 6.1): sign forcing for epsilon = 1 (`lhh_sign_forced`) and cyclic quadrant forcing (`lhh_same_quadrant`, `lhh_all_neighbors_same_quadrant`), with citation fixed to Corollary 5.14 (p. 25).
  - Proposition 2: sharp linear-in-deviation area bound for `++-` and `--+` triangles with exact equality characterization (`prop2_plus_plus_minus`, `prop2_minus_minus_plus`, `prop2_plus_plus_minus_eq_iff`, `prop2_equality_witness`).
  - Corollary 1: pointwise constant-deviation upper bound `Area(T) <= 8*epsilon/sqrt(3)` over all edge-sign patterns (`corollary1_const_dev`), extending Theorem 1.3 beyond parallelogram tilings.
- Status remains `part`: general Conjecture 6.1 with arbitrary varying vertex deviations remains open.
- Added standalone page [`docs/solved/burlacu-hager-hildebrand-continuous-triangulation-xy.html`](../docs/solved/burlacu-hager-hildebrand-continuous-triangulation-xy.html) and updated `problems.json`, `OPEN_PROBLEMS_SOLVED.md`, `verification/ledger/`, and synced site figures.
- Counts: 249 solved (190 in full, 59 in part), 252 entries in all (249 solved + 2 earlier + 1 withdrawn).
