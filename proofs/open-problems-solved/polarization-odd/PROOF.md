> Priority note (30 December 2026). Answered earlier by others. FrontierEcon (Synth Laboratories), [FE226](https://github.com/synth-laboratories/econ/tree/main/solutions/FE226/v1/), an AI-generated solution dated 21 December 2026 and labelled by them 'Lean checked, human review pending'; we have not checked their Lean file, gives, according to their write-up, the greatest polarization for every odd number of at least three and every prior. This includes all that is proved here and the cases that we had left open. Our answer came later, on 26 December 2026, and our search had missed it. Not counted as solved here.

# The most that beliefs can be spread among an odd number of agents

Written by an AI, 26 December 2026. The same result is checked in `Main.lean` (last two theorems, `odd_agents` and `three_agents`; axioms propext, Classical.choice, Quot.sound only).

**Setting.** A state θ in {0, 1}, prior μ of state 1, n agents, any joint private information. x_i is agent i's posterior, S the sum of the x_i, T = S/n. Polarization is E[(1/n) Σ x_i² - T²]. V_n(μ) is its greatest value.

**Asked** (Arieli and Babichenko, arXiv 2202.01846v1, p. 14): the precise value for odd n. They prove (1 - 1/n²) μ(1-μ)/4 <= V_n(μ) <= μ(1-μ)/4, and that the upper bound is the value for even n. Their Example 1 (n = 3, μ = 1/2) has 14/243.

**Answer.**
1. For every odd n >= 3 and every μ in [1/n, 1-1/n]: V_n(μ) = μ(1-μ)/4, as for even numbers. (Lean.)
2. For n = 3 and every μ: V_3(μ) = 2μ(1-μ)(1+3μ)/(9(1+μ)²) for μ <= 1/3; μ(1-μ)/4 on [1/3, 2/3]; 2μ(1-μ)(4-3μ)/(9(2-μ)²) for μ >= 2/3. (Lean.) So three agents are settled at every prior. At μ = 1/2 it is 1/16, against 14/243 in the example.
3. For odd n and μ < 2/(n(n-1)) the upper bound is not reached. (On paper only, below.)

**What this does not say.** For n >= 5 and priors below 1/n (or above 1-1/n) the exact value is not given: this is a part of the question that stays open here. On a grid, the bound is met at some single priors there and not between them.

## 1. When the bound is reached
Since E[x_i² | x_i] = E[θ x_i | x_i], E Σ x_i²/n = E[θT]; and E[T] = μ. So the polarization is E[θT - T²] = E[(θ+μ)T - T² - μθ] + E[μθ - μT] = E[(θ-μ)²]/4 - E[(T - (θ+μ)/2)²] = μ(1-μ)/4 - E[(T - (θ+μ)/2)²].
The bound (theirs) follows, and it is reached exactly when S = n(θ+μ)/2 always. `quarter` in Lean is the bound; `Sys` is this condition.

## 2. A structure that reaches it, n = 2m+1, 1/n <= μ <= 2/n
Let a = nμ/2 (so 1/2 <= a <= 1), c = 1/(2m), z = (a-1/2)/m, D = 1+(2m-2)a. Four profiles, handed out in random order:

| state | chance (with the state) | beliefs | sum |
|---|---|---|---|
| 1 | (1-μ)a/D | a once, 1 m times, c m times | a+m+1/2 |
| 1 | μ - (1-μ)a/D | 1 m+1 times, z m times | a+m+1/2 |
| 0 | (1-μ)(1-a)/D | a once, 0 2m times | a |
| 0 | (1-μ)(1-(1-a)/D) | 0 once, c m times, z m times | a |

The sums are n(θ+μ)/2. The chances are not negative: the second is a(2m-1)(2a-1)/(nD); (1-a)/D <= 1 is plain. Each belief is right (chance of the belief with state 1 times (1 - belief) = chance with state 0 times the belief): for a, (1-μ)a(1-a)/D on both sides; for c, a(2m-1)/(2mD) times (1-μ) on both sides; for z by the same sum. A random order makes it hold for each agent. (`Sys.base`, `realize`.)

**From n to n+2.** Add one agent who is told the state and one who is told nothing: beliefs θ and μ, both right, and the sum grows by θ+μ. So the structure for (n, μ) gives one for (n+2, μ). (`Sys.add_pair`.) The intervals [1/k, 2/k] for odd k from 3 to n cover [1/n, 2/3], since 2/(k+2) >= 1/k. Exchanging the names of the states gives the rest up to 1-1/n. (`Sys.all`, `symm`.)

## 3. Three agents, μ <= 1/3
Reached by h = 2μ/(1+μ): in state 1 one agent, picked at random, is told, the two others believe h; in state 0 one agent believes h, the two others know it is 0. (`low_attained`.)

*Nothing does better.* For any bounded measurable λ, E[λ(x_i)(θ - x_i)] = 0. So the polarization is E[polar(x) + Σ λ(x_i)(θ-x_i)], at most μ u1 + (1-μ) u0 when the bracket is at most u1 in state 1 and u0 in state 0 for all x in [0,1]³ (`upper`). Take b = sqrt(2h³) <= h <= 1/2 and 9λ(x) = φ(x)+3x, φ(x) = -2b for x <= b, -(b²+x²)/x above.
- State 0: 9 times the bracket is Σ p(x_i) - S², p(x) = 2bx up to b and b²+x² above. It is at most b² (cases by how many x_i exceed b; `state0`).
- State 1: 9 times the bracket is ΣF(x_i)+3S-S², F(x) = φ(x)(1-x), at most (1+2h)(2-2h)-2(h+2h²)(1-h) (`state1`). With C(x) = x²-x+b²-2h²-2h(h-x)-F(x), which is 2h(x-h)²/x for x >= h and never negative, this is G(x)+ΣC(x_i) >= 0 with G = 2(x1x2+x1x3+x2x3)-2(1+h)S+2+6h²-2h³, by cases on how many x_i lie below h (`case0`, `case1`, `case2`).
Put together, (μ u1+(1-μ)u0) is the formula.

## 4. Below 2/(n(n-1)) the bound is not reached (paper only)
Suppose it is, with 0 < μ < 1/n, a = nμ/2 < 1/2. In state 0 the sum is a, so no belief there exceeds a. A belief strictly between 0 and 1 that occurs in state 1 occurs in state 0 too, so in state 1 every belief is 1 or at most a. There the sum is a+m+1/2, so at most m beliefs are 1, and a+m+1/2 <= m+(m+1)a, that is a >= 1/(2m), μ >= 2/(n(n-1)).

## Near works
Dubins and Pitman (1980); Arieli, Babichenko, Sandomirskiy and Tamuz (2021), two agents; Arieli and Babichenko (2022), even numbers, the bound and the way of posing it; Smolin and Yamashita (2022, version of 2026), even numbers. The method of a multiplier for the calibration condition is known linear programming duality.
