# anshelevich-shapley-pos

Undirected Shapley network design games: a larger lower bound on the worst-case price of stability.

- Problem number: 297 (`part`, `cs.GT / econ.TH`, Sig 5/5)
- Edition: `v53.233` (29 December 2026); Lean file and corrections in `v53.239` (30 December 2026)
- Audits: `swarm6/gate/anshelevich-pos-v2/GATE.md` (proof report) and a second gate on the Lean file (verdict pass with changes, recorded in `verification/ledger/`)

## Result

Lean 4 with Mathlib (standard axioms only) checks that for every δ > 0 there is a finite undirected Shapley network design game (players with their own terminal pairs, equal cost sharing, positive edge costs) whose price of stability is at least 8,220,618,327/3,430,544,777 − δ; so the worst-case price of stability of these games is at least 2.396. The formalisation is adapted from TruthMines by tomato414941 (github.com/tomato414941/truth-mines, commit 1ff5b838c9bf, MIT licence), which proved 39,745,444/17,025,863 (about 2.334) by the same method; new here are the five-chord gadget, its finite certificate and the resulting bound. Checked by AI; no human referee.

Previous lower bounds: 348/155 (about 2.245; Bilò, Caragiannis, Fanelli and Monaco, refereed) and 39,745,444/17,025,863 (about 2.334; TruthMines by tomato414941, unrefereed, the same method). We found no larger published bound (searched 30 December 2026).

Explicit instances from the same family: PoS(G(3, 1)) >= 9,262,256,431 / 3,906,250,000 and PoS(G(5, 1)) >= 3,647,351,899,074,529 / 1,525,878,906,250,000.

## Not proved

Not formalised: upper bounds or exact price of stability values, any game at the boundary point, optimality of the parameter vector, the exploratory sweep over other gadgets, and literature statements. The number of players grows along the family. The general upper bound question remains open.

## Files

- `Anshelevich.lean` (imports Mathlib only; Lean/Mathlib v4.36.0) and `STATEMENT.md`, what the file proves.
- `LICENSE-truth-mines`. `Anshelevich.lean` is adapted from TruthMines, Copyright (c) 2026 tomato414941, MIT licence; the notice is in `LICENSE-truth-mines` and applies to the adapted parts. The Apache licence of this repository does not replace it.
- `PROOF.md`: written report.
- `certify_34543.py`: self-contained exact check of the gadget inequalities in Python (standard library only); independent of the Lean file.

Companion package: [github.com/sebthedoc/anshelevich-shapley-pos](https://github.com/sebthedoc/anshelevich-shapley-pos).
