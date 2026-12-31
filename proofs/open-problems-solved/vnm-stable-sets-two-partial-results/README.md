# Stable sets of constant-sum games: two partial results

Status: part only (`part`). The question stays open.

Question: does every superadditive constant-sum game have a von Neumann-Morgenstern stable set? It is open whether every superadditive constant-sum game has a stable set. F. Forgó (Acta Oeconomica 54(1), 2004, p. 84) writes: "No one could prove or disprove the original conjecture of von Neumann and Morgenstern that every constant-sum game has at least one stable set." Yuan and Sun (hexagonmath.org/2612.02430v1, December 2026, Section 8) write that their theorem "does not decide existence for arbitrary constant-sum games without a payment constraint."

Part only. The question remains open; two special cases are proved.

1. Six players, nearly equal coalition values. Take a zero-normalised superadditive constant-sum game on six players with v(N) = 1. Suppose every two-player coalition is worth within ε of a, and every three-player coalition within ε of b or of 1−b, where 0 < a ≤ 1/15, ε ≤ a/30 and b+ε ≤ 1/2. Then the game has a stable set.
2. Five or more players, near a symmetric game. For every n ≥ 5 one explicit finite set of payoff vectors is stable for all zero-normalised constant-sum games with v(N) = 1 in which the value of each coalition S of 2 to n−2 players differs from |S|/n by less than 1/(n(n−1)²). The set consists of all permutations of (0, m, ..., m)/m² and of (m−2, m−1, ..., m−1, m, m)/m², where m = n−1. Superadditivity is not assumed here.

For four players an explicit finite stable set on a region of games was already given by von Neumann and Morgenstern (Theory of Games and Economic Behavior, 3rd ed., pp. 321 to 329, as reported by Lucas and Michaelis, SIAM Journal on Algebraic and Discrete Methods 3(4), 1982, Section 4.4).

Both statements are checked in Lean 4 with Mathlib (standard axioms only: propext, Classical.choice, Quot.sound). The proofs and the checks were produced by AI agents; no person has reviewed them. The Lean files are the only written proof published here.

## Files

- `Statement.lean`: both results restated with imputation, domination and stable set written out (`VNMStable.near_equal`, `VNMStable.astar`, `VNMStable.astar_finite`), and an example that meets the hypotheses of the first (`VNMStable.ex_stable`). Read this file first. In `astar` the game is scaled so that v(N) = (n−1)².
- `KAll.lean` (result 1) and `AStarN.lean` (result 2) hold the main theorems; the other files are the steps behind result 1. Notes in their comments point to working files that are not published.

## Prior work

On 31 December 2026 we searched Google (English and Russian), zbMATH, the arXiv API, DataCite, Zenodo and public code collections on GitHub, and read parts of the older literature on finite and symmetric stable sets. We found no earlier statement of these two results and nothing stronger. Several older works could not be read in full: Sokolina 1985 and 1986 (summaries only; her sets are the closest to the constructions behind result 1), Lucas 1992 (Handbook of Game Theory, chapter 17; snippets only), Michaelis 1981 (thesis) and Lucas et al., Cornell TR 523. Symmetric games inside result 1 may have older solutions; this was not checked. We therefore make no claim of priority.
