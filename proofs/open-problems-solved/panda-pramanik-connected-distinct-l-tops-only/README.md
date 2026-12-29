# Problem 258: Are all connected with distinct neighbours domains L-tops-only?

Status: Part-solved. Edition v53.190.

Source: Abinash Panda, Anup Pramanik, and Ragini Saxena, "Local Strategy-proofness and Dictatorship", arXiv:2507.00913v3 [econ.TH], 11 Oct 2026 (PDF dated 14 Oct 2026). The question is stated as open in the Abstract (p. 1), Section 4 (p. 15), and Section 6 (p. 21).

*The question.* On a finite set of `m >= 3` alternatives and `n >= 2` voters, is every minimally rich domain that is connected with distinct neighbours (CDN) necessarily L-tops-only, meaning every unanimous and locally strategy-proof social choice function on the domain depends only on the voters' top alternatives?

*The answer (in part).* Yes for `m = 3` and `m = 4` alternatives with `n = 2` voters, unconditionally. More generally, for `n = 2` voters and any `m`, whenever two distinct top-connected components `C_a` and `C_c` are either adjacent or share two adjacent common neighbours `C_b` and `C_d` with pairwise distinct tops, every unanimous and locally strategy-proof social choice function is constant on `C_a x C_c` with value in `{a, c}`. The general conjecture for `m >= 5` with `n = 2` and for `n >= 3` voters remains open.

*What Lean checks.* In this folder, [`PandaPramanik.lean`](PandaPramanik.lean) compiles via `wave216-open-problem/lean_slot.sh` with exit code 0, zero forbidden tokens (no sorry, admit, native_decide, axiom, unsafe, implemented_by, or extern), and depends strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]` (see [`axioms.txt`](axioms.txt)). Two minor unused-`Fin.ext_iff` linter warnings appear in `simp` at lines 880 and 1039. Lean verifies all six theorems unconditionally:
- Top-entry barriers: `PandaPramanik.lemma0_top_entry_left` and `PandaPramanik.lemma0_top_entry_right`.
- Adjacent-component theorem: `PandaPramanik.lemma1_edge_component`.
- General two-path theorem (any `m`): `PandaPramanik.lemma2_two_path`.
- Complete `n = 2` resolutions: `PandaPramanik.corollary_m3_n2` and `PandaPramanik.corollary_m4_n2`.

*What remains open.*
- `m >= 5` with `n = 2`, when the top-connected-component adjacency graph contains pairs of distinct components at distance at least 2 with fewer than 2 common neighbours (for example, a chordless `C_5` or split-TCC domains).
- `n >= 3` voters (in particular `m = 4, n = 3`).

*Verification.* Independent Gate review passed on 29 December 2026 (`swarm6/gate/panda-pramanik/GATE.md`). Proofs are summarized in [`PROOF.md`](PROOF.md). No human expert has reviewed this result.
