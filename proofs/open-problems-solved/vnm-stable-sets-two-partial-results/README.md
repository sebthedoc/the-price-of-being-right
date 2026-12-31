# Stable sets of constant-sum games: partial results

Status: part only (`part`). The question stays open.

*Who asked.* It is open whether every superadditive constant-sum game has a stable set. F. Forgó (Acta Oeconomica 54(1), 2004, p. 84) writes: "No one could prove or disprove the original conjecture of von Neumann and Morgenstern that every constant-sum game has at least one stable set." Yuan and Sun (hexagonmath.org/2612.02430v1, December 2026, Section 8) write that their theorem "does not decide existence for arbitrary constant-sum games without a payment constraint."

*Answer.* Part only. The question remains open; special cases are proved.

In results 1 to 3 the game is a zero-normalised superadditive constant-sum game on six players with v(N) = 1.

*1. Six players, nearly equal coalition values.* Suppose every two-player coalition is worth within ε of a, and every three-player coalition within ε of b or of 1−b, where 0 < a ≤ 1/15, ε ≤ a/30 and b+ε ≤ 1/2. Then the game has a stable set.

*2. Six players, small two-player coalitions.* Suppose every two-player coalition is worth at most 1/12 and, for some β < 1/6, every three-player coalition is worth at most β or at least 1−β. Then the game has a stable set, except possibly when every pair of players lies in exactly two of the three-player coalitions worth at least 1−β. That exceptional pattern is not settled here.

*3. Six players, middle values.* Suppose every two-player coalition is worth between 0.28 and 0.35, and every three-player coalition between 0.45 and 0.55. Leave out one player i. For each k among the other five let f(k) be (the sum of v({k,j}) over the other four of them, minus 1)/3, and call a coalition {k,p,q} of three of the five high for k if v({k,p,q}) > v({k,p}) + v({k,q}) − f(k). Suppose that for some i the following hold. (a) Each k has at most one high coalition. (b) If {k,a,b} is high for k, then every other coalition {k,p,q} of the five has v({k,p,q}) ≤ v({k,p}) + v({k,q}) − s, where s = (3f(k) − v({k,a}) − v({k,b}) + v({k,a,b}))/2. (c) v({p,q}) ≤ v({i,p}) + f(q) for all different p, q among the five (this holds automatically if no two-player coalition is worth more than 0.34). Then the game has a stable set.

*4. Five or more players, near a symmetric game.* For every n ≥ 5 one explicit finite set of payoff vectors is stable for all zero-normalised constant-sum games with v(N) = 1 in which the value of each coalition S of 2 to n−2 players differs from |S|/n by less than 1/(n(n−1)²). The set consists of all permutations of (0, m, ..., m)/m² and of (m−2, m−1, ..., m−1, m, m)/m², where m = n−1. Superadditivity is not assumed here.

The proof of result 3 rests on a statement about five-player games, which need not be constant-sum. Take a zero-normalised superadditive game on five players with v(N) = 1 in which all f are positive, each player k either has A(k) in the core or has exactly one high coalition, and a list of further linear inequalities in the coalition values holds. Then an explicit set is stable: the core, line segments, and triangular pieces for the players with a high coalition (the list is in [`M5Arm.lean`](M5Arm.lean)). A version that allows f ≤ 0 is in [`M5Any.lean`](M5Any.lean), for players without a high coalition, again under its own list of inequalities.

*Known before.* For four players an explicit finite stable set on a region of games was already given by von Neumann and Morgenstern (Theory of Games and Economic Behavior, 3rd ed., pp. 321 to 329, as reported by Lucas and Michaelis, SIAM Journal on Algebraic and Discrete Methods 3(4), 1982, Section 4.4). Games in which every coalition is worth 0 or 1, which include corners of the region in result 2, have classical stable sets (the imputations that pay only the members of one minimal winning coalition).

*What is checked.* The statements are checked in Lean 4 with Mathlib (standard axioms only: propext, Classical.choice, Quot.sound). The proofs and the checks were produced by AI agents; no person has reviewed them. The Lean files are the only written proof published here.

*How we searched.* On 31 December 2026 we searched Google (English and Russian), zbMATH, the arXiv API, DataCite, Zenodo and public code collections on GitHub, and read parts of the older literature on finite and symmetric stable sets. For results 2 and 3 and the five-player statement we searched again the same day with web search, zbMATH, DataCite, Zenodo and GitHub code search. We found no earlier statement of these results and nothing stronger. Several older works could not be read in full: Sokolina 1985 and 1986 (summaries only; her sets are the closest to the constructions behind results 1 and 2), Lucas 1992 (Handbook of Game Theory, chapter 17; snippets only), Michaelis 1981 (thesis) and Lucas et al., Cornell TR 523. Symmetric games inside results 1 and 3 and the five-player statement may have older solutions; this was not checked. We therefore make no claim of priority.

## Files

- `Statement.lean`: both results restated with imputation, domination and stable set written out (`VNMStable.near_equal`, `VNMStable.astar`, `VNMStable.astar_finite`), and an example that meets the hypotheses of the first (`VNMStable.ex_stable`). Read this file first. In `astar` the game is scaled so that v(N) = (n−1)².
- `KAll.lean` (result 1) and `AStarN.lean` (result 2) hold the main theorems; the other files are the steps behind result 1. Notes in their comments point to working files that are not published.
- `Statement2.lean`: results 2 and 3 restated, with examples.
- `IIIb.lean` (result 2), `M5ArmCor.lean` (result 3), `M5Arm.lean` and `M5Any.lean` (five-player statements). Notes in their comments point to working files that are not published.
