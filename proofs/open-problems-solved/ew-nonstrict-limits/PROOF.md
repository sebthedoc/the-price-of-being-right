> Priority note (30 December 2026). Answered earlier by others. A manuscript in the repository [EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/cyclic-exponential-weights-moment-transition), of 28 November 2026 (Theorem 3.2 and Proposition 3.3), claims that on every odd cycle of at least three players a pure equilibrium that is not strict, and whose support is smaller than that of another such equilibrium, is the limit with probability one. It is a written proof, without Lean, and we have not checked it. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# Proof: play by exponential weights can come to rest at a pure equilibrium that is not strict

Written by an AI, 26 December 2026. The same proof is checked in `Main.lean`.

**The game.** Four players, each with the actions F and T. F always earns 0. Players 0, 1, 2 stand in a ring. T earns player i the sum of what the others' T add: +1/2 if the player before (i − 1) plays T, −2 if the player after (i + 1) plays T. Player 3 affects nobody; T earns this player −2 for every one of 0, 1, 2 who plays T.

The pure profile x = (F, F, F, F) is a Nash equilibrium. It is not strict: a player who changes alone earns 0 as before. So does every profile in which 0, 1, 2 play F and 3 mixes; these are equilibria with equalizing payoffs (NEEP), with larger support than x. So x is a pure, non-strict NEEP and its support is not maximal.

**Theorem.** Let all learning rates be 1 and all starting weights 24 for F and 1 for T. Then the mixed actions converge to x with probability at least 1/2.

**Proof.** Let r_i(t) be the weight of T over the weight of F for player i; player i plays T with probability p_i = r_i/(1 + r_i). At the start r_i = 1/24. Put α = e^{1/2} < 1.6488 and β = e^{−2} < 0.1354. After each stage r_i (i in the ring) is multiplied by α if i − 1 played T and by β if i + 1 played T; r_3 is multiplied by β for each of 0, 1, 2 who played T.

*1. The sum falls on average.* Let S = r_0 + r_1 + r_2 and Q = r_0 r_1 + r_1 r_2 + r_2 r_0. The draws are independent, so the mean factor of r_i is (1 + (α − 1)p_{i−1})(1 − (1 − β)p_{i+1}), at most 1 + (α − 1)p_{i−1} − (1 − β)p_{i+1}. As long as S ≤ 1/4, 0.8 r ≤ p ≤ r for each of them. Each pair of neighbours is counted once with 0.6488 and once with −0.8 · 0.8646 = −0.69168. So the mean of the next S is at most S − Q/25.

*2. The sum stays small with probability at least 1/2.* Stop S when it first exceeds 1/4. The stopped sum, plus Q/25 added up over the stages until then, is a non-negative supermartingale that begins at 1/8. So S ever exceeds 1/4 with probability at most 1/2. A non-negative supermartingale converges almost surely. So on the event that S never exceeds 1/4, almost surely S converges to some s and ΣQ is finite.

*3. s = 0.* Suppose s > 0. Q goes to 0 and no r_i grows more than twofold in a stage, so in the long run one and the same r_i stays above a positive number. As ΣQ is finite, Σ r_{i+1} and Σ r_{i−1} are finite. By Lévy's form of the Borel and Cantelli lemma, player i − 1 = i + 2 then plays T only finitely often. After that r_{i+1}, which only this player can lower, never falls. But it is positive and tends to 0: a contradiction.

*4. The fourth player.* Now r_0, r_1, r_2 tend to 0. As r_0 is positive and tends to 0, player 1 plays T infinitely often. Each time r_3 is multiplied by β, and it never rises. So r_3 tends to 0. All p_i tend to 0, that is, the mixed actions converge to x. ∎

**Why it holds, in words.** While one of the three in the ring still tries T now and then, it makes T a little better for the next and much worse for the one before. The next in the ring takes over, but at a lower level than the one it follows: what it drives down in its forerunner is more than what it gains. So the experimenting goes round and round, each time smaller, and never stops in anybody's hands. In the authors' Example 6, with two players, this does not happen: the one who tries more drives out the other's trying and then goes on at a constant rate (their Lemma 6).

**What is used of others.** The process, the notion of NEEP and Theorem 2 (every limit is a NEEP) are of D'Andrea, Gensbittel and Renault. That play among three in a ring can circle ever closer to a corner is an old theme of evolutionary games (rock, paper, scissors with losses larger than gains). Martingale convergence and Lévy's lemma are standard; Lean takes them from Mathlib.
