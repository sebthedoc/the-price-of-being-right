# Stable sets of constant-sum games: partial results

Status: part only (`part`). The question stays open.

*Who asked.* It is open whether every superadditive constant-sum game has a stable set. F. Forgó (Acta Oeconomica 54(1), 2004, p. 84) writes: "No one could prove or disprove the original conjecture of von Neumann and Morgenstern that every constant-sum game has at least one stable set." Yuan and Sun (hexagonmath.org/2612.02430v1, December 2026, Section 8) write that their theorem "does not decide existence for arbitrary constant-sum games without a payment constraint."

*Answer.* Part only. The question remains open; special cases are proved.

A payoff vector dominates another through a nonempty coalition S if every member of S gets more and the members together get at most v(S). A set of payoff vectors is stable if none of its points dominates another and every payoff vector outside it is dominated by one of them.

In results 1 to 3 the game is a zero-normalised superadditive constant-sum game on six players with v(N) = 1.

*1. Six players, nearly equal coalition values.* Suppose every two-player coalition is worth within ε of a, and every three-player coalition within ε of b or of 1−b, where 0 < a ≤ 1/15, ε ≤ a/30 and b+ε ≤ 1/2. Then the game has a stable set.

*2. Six players, small two-player coalitions.* Suppose every two-player coalition is worth at most 1/12 and, for some β < 1/6, every three-player coalition is worth at most β or at least 1−β. Then the game has a stable set, except possibly when every pair of players lies in exactly two of the three-player coalitions worth at least 1−β. That exceptional pattern is not settled here.

*3. Six players, middle values.* Suppose every two-player coalition is worth between 0.28 and 0.35, and every three-player coalition between 0.45 and 0.55. Suppose that for some player i the following holds for every two players p, q among the other five: with a, b, c the three players other than i, p and q, (v({p,q,a}) + v({p,q,b}) + v({p,q,c}) − 1)/2 ≤ v({p,q}). Then the game has a stable set in which player i gets nothing. The conditions of the earlier version of this result (at most one "high" coalition per player, and more) imply this one, so that version is a special case.

If every two-player coalition is worth between 0.28 and 0.35 and every three-player coalition between 0.48 and 0.52, that condition holds for every player i. So every such game has a stable set, and for each player there is one in which that player gets nothing. Here superadditivity is not needed: it is enough that the game is constant-sum with v(i) = 0 and v(N) = 1. The bound 0.52 is where this argument stops; nothing is claimed about games beyond it.

*4. Five or more players, near a symmetric game.* For every n ≥ 5 one explicit finite set of payoff vectors is stable for all zero-normalised constant-sum games with v(N) = 1 in which the value of each coalition S of 2 to n−2 players differs from |S|/n by less than 1/(n(n−1)²). The set consists of all permutations of (0, m, ..., m)/m² and of (m−2, m−1, ..., m−1, m, m)/m², where m = n−1. Superadditivity is not assumed here.

*5. Five players.* Result 3 rests on a statement about five-player games, which need not be constant-sum. Take a zero-normalised superadditive game on five players with v(N) = 1 in which every coalition of two is worth between 0.28 and 0.35, of three between 0.45 and 0.55, and of four between 0.65 and 0.72, and in which for every two players p, q, with a, b, c the other three, (v({p,q,a}) + v({p,q,b}) + v({p,q,c}) − 1)/2 ≤ v({p,q}). Then the game has a stable set. No game in these ranges is constant-sum, so this statement answers nothing about the question above except through result 3.

Two further statements about five-player games hold without these ranges, each under its own list of linear inequalities: sets made of the core, line segments and triangular pieces are stable ([`M5Arm.lean`](M5Arm.lean), [`M5Any.lean`](M5Any.lean)).

*Known before.* For five-player games in which all players are interchangeable and the core is not empty, symmetric stable sets were obtained by S. Muto (International Journal of Game Theory 12, 1983, pp. 207 to 223; we have read the abstract and a review, not the paper). So for the symmetric games covered by result 5 existence was already known, and for the symmetric six-player game in result 3 it follows from this by the step that result 3 uses. For four players an explicit finite stable set on a region of games was already given by von Neumann and Morgenstern (Theory of Games and Economic Behavior, 3rd ed., pp. 321 to 329, as reported by Lucas and Michaelis, SIAM Journal on Algebraic and Discrete Methods 3(4), 1982, Section 4.4). Games in which every coalition is worth 0 or 1, which include corners of the region in result 2, have classical stable sets (the imputations that pay only the members of one minimal winning coalition).

*What is checked.* Results 1 to 5 are checked in Lean 4 with Mathlib (standard axioms only: propext, Classical.choice, Quot.sound). The files for results 3 and 5 are too many for the automatic check of this repository, which does not compile them: they were rebuilt from clean sources on a separate machine (264 modules, among them the 260 published, each also passed leanchecker, against an existing Mathlib build). The proofs and the checks were produced by AI agents; no person has reviewed them. The Lean files are the only written proof published here.

*How we searched.* On 31 December 2026 we searched Google (English and Russian), zbMATH, the arXiv API, DataCite, Zenodo and public code collections on GitHub, and read parts of the older literature on finite and symmetric stable sets; for results 2, 3 and 5 we searched again that day and on 1 January 2027. Apart from the work named above we found no earlier statement of these results and nothing stronger. Several older works could not be read in full: Sokolina 1985 and 1986 (summaries only; her sets are the closest to the constructions behind results 1 and 2), Lucas 1992 (Handbook of Game Theory, chapter 17; snippets only), Michaelis 1981 (thesis), Lucas et al., Cornell TR 523, Bondareva's working paper 185 and the text of Muto 1983. Symmetric games inside result 1 may have older solutions; this was not checked. We therefore make no claim of priority.

## Files

- `Statement.lean`: both results restated with imputation, domination and stable set written out (`VNMStable.near_equal`, `VNMStable.astar`, `VNMStable.astar_finite`), and an example that meets the hypotheses of the first (`VNMStable.ex_stable`). Read this file first. In `astar` the game is scaled so that v(N) = (n−1)².
- `KAll.lean` (result 1) and `AStarN.lean` (result 2) hold the main theorems; the other files are the steps behind result 1. Notes in their comments point to working files that are not published.
- `Statement2.lean`: results 2 and 3 restated, with examples.
- `IIIb.lean` (result 2), `M5ArmCor.lean` (result 3), `M5Arm.lean` and `M5Any.lean` (five-player statements). Notes in their comments point to working files that are not published.
- [`proofs/open-problems-partial/vnm-stable-sets-h5/`](../../open-problems-partial/vnm-stable-sets-h5/README.md): results 3 and 5; build with `StatementNarrow.lean` as root (it imports `StatementH5` and `Narrow6`).
