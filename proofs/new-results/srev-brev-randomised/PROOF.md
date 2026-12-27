# REV > 2.2007 · max{SREV, BREV}: proof

Section 0 is the whole claim; the rest proves it.

## 0. Claim

> **Partial result (computer-assisted, not peer reviewed).** For one additive buyer and independent items, there is a product distribution with finitely many items and
> finitely many values such that REV > 2.2007 · max{SREV, BREV}. The witness is a truthful, individually
> rational mechanism that sells lotteries (it is randomised). The instance is obtained from a many-items limit
> and is astronomically large. Compared with the lower bound 2.19 stated by Giannakopoulos and Hahn
> (arXiv 2609.35711v3), this is a small numerical increase for randomised mechanisms; the upper bound 2.5 and
> the exact ratio remain open. The authors of that paper report having seen slightly better, unpublished
> instances, so we claim no priority.

Not claimed: a solution of the open problem; anything about the upper bound; an improvement of the
deterministic lower bound (the paper's own instance with its own mechanism already evaluates to 2.190980);
optimality or priority; an instance small or explicit enough to build.

**Definitions.** There are m items with independent values X_i ≥ 0; the buyer's value of a set is the sum.
REV is the supremum of expected payment over truthful (incentive compatible and individually rational)
mechanisms, with allocation probabilities in [0,1]^m. SREV = Σ_i sup_p p·P(X_i ≥ p).
BREV = sup_p p·P(Σ_i X_i ≥ p).

The device of a "block" of tiny items that behaves like a constant is taken from the paper (Appendix D), and so is
the basic form of the mechanism: an entry-fee menu on some items plus a separately priced bundle of the block.
The mechanism here differs in having several fee tiers that sell lotteries.

## 1. Parameters

H = 200 and c = 1. There are nine groups j, each of type C or E, with a rational λ_j > 0 and integers
1 ≤ a_j ≤ b_j. (The file `certificate.json` holds the same numbers.)

| j | type | λ_j | a_j | b_j |
|---|------|-----|-----|-----|
| 1 | C | 4433567/100000000 | 5 | 259 |
| 2 | C | 125105291/1000000000 | 63 | 394 |
| 3 | C | 99485109/1000000000 | 18 | 280 |
| 4 | E | 796727/5000000 | 655 | 1722 |
| 5 | E | 211368451/1000000000 | 483 | 1436 |
| 6 | E | 4421443/100000000 | 575 | 1527 |
| 7 | E | 63619891/1000000000 | 627 | 1735 |
| 8 | E | 64342287/1000000000 | 636 | 1735 |
| 9 | E | 188183471/1000000000 | 788 | 1920 |

Five tiers k with θ_k ∈ [0,1] and fee F_k ≥ 0:

| k | θ_k | F_k |
|---|-----|-----|
| 1 | 1/2 | 317499/250000 |
| 2 | 500097/1000000 | 254073/200000 |
| 3 | 10193/20000 | 656383/500000 |
| 4 | 31259/62500 | 635281/500000 |
| 5 | 1 | 728847/200000 |

Put Λ = Σ_j λ_j (= 1).

## 2. The distribution D(N, n)

N and n are integers, N large enough that λ_j H/(N a_j) ≤ 1 for all j.

* **Group items.** Group j has N i.i.d. items. Each takes values in {0} ∪ {v/H : v = a_j, …, b_j} with
  P[X ≥ v/H] = λ_j H/(N v) for a_j ≤ v ≤ b_j (and P[X > b_j/H] = 0).
* **Block items.** There are n² i.i.d. items. Put H_n = 1 + 1/2 + … + 1/n and u = c/(n² H_n). Each takes
  values in {u, 2u, …, nu} with P[Y ≥ ku] = 1/k for k = 1, …, n.

All items are independent. D(N, n) has 9N + n² items, each with finitely many values.
Let Z_N be the total value of the group items and Z_B that of the block items.

## 3. SREV

A group item of group j: for 0 < p ≤ a_j/H we have P[X ≥ p] = P[X ≥ a_j/H], so p·P[X ≥ p] ≤ λ_j/N.
For (v−1)/H < p ≤ v/H with a_j < v ≤ b_j we have P[X ≥ p] = P[X ≥ v/H], so again p·P[X ≥ p] ≤ λ_j/N.
For p > b_j/H it is 0. Equality holds at p = a_j/H. So the item earns exactly λ_j/N.
A block item earns exactly u by the same argument (ku · 1/k = u). Hence

    SREV = Λ + n² u = Λ + c/H_n  →  Λ   as n → ∞.

## 4. Two limits

**Block.** E[Y] = u Σ_{k≤n} P[Y ≥ ku] = u H_n, so E[Z_B] = c. Also
E[Y²] = u² Σ_{k≤n} (2k−1) P[Y ≥ ku] ≤ 2 n u². Hence Var(Z_B) ≤ 2 n³ u² = 2c²/(n H_n²) → 0.

**Group items.** Let K_{j,v} be the number of items of group j with value v/H, and K = (K_{j,v}). For each j
this is a multinomial count over N trials with cell probabilities q_{j,v}/N, where

    q_{j,v} = λ_j H (1/v − 1/(v+1))  for a_j ≤ v < b_j,      q_{j,b_j} = λ_j H / b_j.

The groups are independent. So, as N → ∞, K converges in distribution to Π = (Π_{j,v}), independent
Poisson variables with means q_{j,v}. K lives in a countable set, so the convergence is in total variation.
Consequently Z_N = Σ (v/H) K_{j,v} converges in total variation to Z = Σ (v/H) Π_{j,v}; in particular
P[Z_N ≥ t] → P[Z ≥ t] uniformly in real t. Moreover |K| = Σ K_{j,v}, the number of group items with nonzero
value, is a sum of independent indicators with mean μ = Σ_j λ_j H/a_j (independent of N), so
E|K|² ≤ μ + μ². Hence E Z_N² is bounded uniformly in N.

## 5. BREV

Let β = max{ c, sup over t ∈ {0, 1/H, 2/H, …} of (c+t)·P[Z ≥ t] }.

**Lemma.** limsup BREV(D(N,n)) ≤ β as N, n → ∞ (in any manner).

*Proof.* Suppose not. Then there are a sequence (N, n) → ∞ and prices p (depending on N, n) such that
p·P[Z_N + Z_B ≥ p] → L > β. Pass to a subsequence on which p is bounded or p → ∞.

(a) p → ∞. By Markov, p·P[Z_N + Z_B ≥ p] ≤ E(Z_N + Z_B)²/p. The numerator is bounded by section 4, so the
right side tends to 0. This contradicts L > β ≥ c > 0.

(b) p bounded. Take 0 < ε < 1/H. Then
P[Z_N + Z_B ≥ p] ≤ P[Z_N ≥ p − c − ε] + P[Z_B > c + ε], and the last term tends to 0 by Chebyshev.
If p ≤ c + ε, then p·P[…] ≤ c + ε ≤ β + ε. If p > c + ε, let t be the smallest multiple of 1/H that is
≥ p − c − ε. As Z_N is a multiple of 1/H, P[Z_N ≥ p−c−ε] = P[Z_N ≥ t] = P[Z ≥ t] + o(1). Also
p ≤ c + t + ε. So p·P[Z_N + Z_B ≥ p] ≤ (c+t+ε) P[Z ≥ t] + o(1) ≤ β + ε + o(1).
In both cases L ≤ β + ε. Since ε is arbitrary, L ≤ β, a contradiction. ∎

## 6. The mechanism and its revenue

The mechanism is the sum of two mechanisms on disjoint sets of items. Since the buyer is additive, the sum of
two truthful, individually rational mechanisms is truthful and individually rational.

**Block.** The whole block is offered as one bundle at price c − c/H_n. By Chebyshev,
P[Z_B < c − c/H_n] ≤ Var(Z_B) H_n²/c² ≤ 2/n. So this part earns at least (c − c/H_n)(1 − 2/n) → c.

**Group items.** The buyer may take nothing and pay 0, or choose a tier k, a set A of type-C items and a set B
of type-E items; then they pay F_k, receive each item of A for its group price a_j/H, and receive each item of B
with probability θ_k for the payment θ_k a_j/H. This is a menu of (allocation probabilities, payment) options
that contains the empty option. The direct mechanism that gives each reported value vector an option
maximising the buyer's utility is therefore truthful and individually rational.

In tier k the utility is largest when A and B contain all items with nonzero value (every nonzero value is at
least a_j/H), and then equals s + θ_k e − F_k, where

    s = Σ over type-C items with nonzero value of (value − a_j/H),
    e = the same sum over type-E items.

Let G(e) = max_k (θ_k e − F_k), and let κ(e) be the smallest k attaining it. The mechanism gives tier κ(e),
with all nonzero items, if s + G(e) ≥ 0, and nothing otherwise. This is a utility-maximising option. The
payment is

    f(K) = 1{s + G(e) ≥ 0} · [ F_{κ(e)} + Σ_C K_{j,v} a_j/H + θ_{κ(e)} Σ_E K_{j,v} a_j/H ],

where Σ_C, Σ_E run over (j, v) with j of type C, E. We have 0 ≤ f(K) ≤ max_k F_k + (max_j a_j/H)·|K|.
These variables have uniformly bounded second moments, so they are uniformly integrable. With K → Π in
distribution this gives E f(K) → R := E f(Π).

**A formula for R.** Now let s and e be computed from Π; call them S and E. They are independent, being
functions of disjoint sets of independent counts. Put T(x) = P[S ≥ x]. For independent Poisson counts,
E[Π_{j,v} g(Π)] = q_{j,v} E[g(Π + one point at (j,v))] (Campbell–Mecke). Writing d = (v − a_j)/H:

    R =  E[ F_{κ(E)} T(−G(E)) ]
       + Σ_C q_{j,v} (a_j/H) E[ T(−G(E) − d) ]
       + Σ_E q_{j,v} (a_j/H) E[ θ_{κ(E+d)} T(−G(E+d)) ].                                   (R)

## 7. Conclusion, given the numbers

The block earns → c, the group menu earns → R, SREV → Λ (section 3) and limsup BREV ≤ β (section 5). Hence

    liminf REV(D(N,n)) / max{SREV, BREV}  ≥  (c + R) / max{Λ, β}.

Section 8 shows that the right side exceeds 2.2007. Therefore REV > 2.2007 · max{SREV, BREV} for all
sufficiently large N and n. ∎

## 8. The computer-assisted part (`verify.py certificate.json`)

It bounds R from below and β from above in ball arithmetic (python-flint `arb`, 140 bits), with λ_j, θ_k,
F_k and c as exact rationals.

* **Laws of S, E, Z.** Each is (1/H)·W with W = Σ_{w≥1} w·M_w and M_w independent Poisson of mean r_w. Panjer's
  recursion is exact: P[W=0] = exp(−Σ_{w≥1} r_w), n·P[W=n] = Σ_{w=1}^{n} w r_w P[W=n−w]. For Z, w = v and
  r_w = Σ_j q_{j,w}. For S and E, w = v − a_j over type-C resp. type-E groups; points with w = 0 do not change
  the sum.
* **β.** (c+t)·P[Z ≥ t] is evaluated at every multiple t of 1/H up to 40. For t ≥ 40, Chernoff gives
  P[Z ≥ t] ≤ exp(−t/2 + Σ_{j,v} q_{j,v}(e^{v/(2H)} − 1)), and (c+t)e^{−t/2} is decreasing there, so the bound
  at t = 40 covers all larger t. It is below 0.001.
* **R.** Formula (R) is summed over E = e/H with 0 ≤ e < 30H. All omitted terms are non-negative, so this is a
  lower bound. T(x) = P[S·H ≥ max(0, ⌈Hx⌉)] is computed with exact rational ⌈·⌉, and κ takes the first
  maximiser.

Output (`verify_output.txt`):

    SREV      = 1.00000000000000            (this is Λ)
    BREV      = [1.00000014273710 +/- 3.47e-15]   (this is β)
    menu rev  = [1.20070033404446 +/- 1.37e-15]   (lower bound on R)
    block rev = 1.00000000000000            (this is c)
    ratio     = [2.20070001992293 +/- 1.88e-16]
    certified: ratio > 2.2007000199229303

So (c + R)/max{Λ, β} > 2.2007. To rerun: `pip install python-flint`, then `python verify.py certificate.json`.

## 9. Remarks (not used in the proof)

* The margin above 2.2007 is about 2·10⁻⁸. No explicit N, n are given; the finite instance needed is
  astronomically large. This is an existence statement.
* The parameters were found by heuristic numerical search. Nothing is claimed about their optimality.
* `simulate.py` is a floating-point Monte Carlo sanity check of R; it is not part of the proof.
