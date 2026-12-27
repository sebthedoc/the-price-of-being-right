# BIC welfare gap with correlated values: lower bound 1+ln2/2 → 1+1/e

Status (27 December 2026): gap not closed. Lower bound improved from 1.3466 to 1.3679; upper bound stays e/(e−1) ≈ 1.5820. Theorem A is machine-checked in Lean 4 ([BicGap.lean](BicGap.lean)) and was checked by a second AI agent. Theorem B is a written proof; its statement is also checked in Lean, with other mechanisms ([BicShared.lean](BicShared.lean), lshape_upper). Not peer reviewed; no priority claimed.

## The question (read from arXiv 2308.09964v2, not from the note)
- Upper bound: buyer-offering guarantees e/(e−1) for every joint distribution.
- Theorem 5.13: there are distributions on which no **deterministic** BIC mechanism (ex-post IR, one price
  paid by buyer to seller, only on trade) beats a ratio approaching 1+ln2/2.
- Open (Introduction): close the gap between the two. Randomised BIC mechanisms are a separate open question.
- Literature: web searches, the 18 citing works listed by OpenAlex (titles; a few PDFs skimmed) show no
  solution or improvement of this bound. The search is not exhaustive.

## Theorem A
For every ε>0 there is a finite joint distribution on which every deterministic BIC, ex-post IR mechanism
has OPT/ALG > 1+1/e−ε. (Also covers lotteries over such mechanisms, by averaging. Randomised Bayesian mechanisms are not covered; on these instances they do much better.)

**Family** (the paper's L-shape, other parameters). High buyer value H=1. Unnormalised masses:
(s=0, b=H) has mass 1. Take n, λ∈(0,1), strictly increasing t_1<…<t_n, all close to t=c/n.
- Low buyers (seller value 0): b_i = (t_n/2)·λ^(n−i); G_i = t_i/b_i, G_{n+1}=1; mass x_i = G_i − G_{i+1}.
- Sellers (buyer value H): F_1=1, s_1=t_1 (no mass), and for i<n
  1−s_{i+1} = (1−s_i)(1−t_{i+1}−t_i+λt_{i+1})/(1−t_i), F_{i+1} = (1−t_{i+1})/(1−s_{i+1}); mass y_j = F_j − F_{j−1}.

So F_j=(1−t_j)(1−s_j)⁻¹ and G_i=t_i/b_i. Masses are positive if t_i>λt_{i+1}.

**Lemma (necessary conditions).** Write X_i=Σ_{l≥i}x_l, Y_j=Σ_{r≤j}y_r. As in the paper's Observation 5.6,
BIC + IR force: low buyers trade iff b≥b_i (one price α≤b_i); positive sellers trade with H iff s≤s_j
(one price β≥s_j). Either side may be empty.
- If (0,H) trades at price p: H not imitating b_i gives (1−p)+Y_j(1−β) ≥ 1−α; seller 0 not imitating s_j
  gives p+X_iα ≥ β. Adding: **s_j − b_i ≤ Y_j(1−s_j) + X_i b_i**, i.e. R(b_i)+U(s_j) ≥ 1, where
  R(b_i)=b_i(1+X_i), U(s_j)=(1−s_j)(1+Y_j).
- If (0,H) does not trade: Y_j(1−s_j) ≥ 1−b_i and X_i b_i ≥ s_j.
(Trade off the support only makes deviations more attractive.)

**Proof.** Here R(b_i)=t_i and U(s_j)=1−t_j, so for two non-empty sides the first condition says j≤i.
The second would need R(b_i)+U(s_j) ≥ 2, impossible. With an empty side the welfare is at most that of
"all low buyers only" or "all sellers only". Let A_i=Σ_{l≥i}x_l b_l, C_j=Σ_{r≤j}y_r(1−s_r).
The recursion for s gives b_i(G_i−G_{i+1}) = (1−s_{i+1})(F_{i+1}−F_i), i.e. A_i+C_i is the same for all i
(= A_1 = A_n+C_n). Since A_n=t_n−b_n,

  OPT/ALG = 1 + Σ_{i<n}(t_i − λt_{i+1}) / (F_n + t_n − b_n).

With t=c/n, c=1/(1−λ), t_i→t (1+o(1/n) spread): the sum →1, F_n→e, t_n→0. Hence the ratio → **1+1/e**. ∎

Exact rational instances (`verify.py`, λ=1/1000, c=0.97):

| n | support points | ratio |
|---|---|---|
| 29 | 58 | 1.347176 (first tried n above 1+ln2/2 = 1.346574) |
| 50 | 100 | 1.355781 |
| 100 | 200 | 1.361734 |

## Theorem B: L-shaped distributions with finite support cannot give more than 1+1/e (statement checked in Lean with other mechanisms; this written proof is not)
L-shape: every efficient-trade point has s=0 or b=H (s<H). Then the better of buyer-offering and a fixed
price just below H has ratio ≤ 1+1/e, for finite support. So Theorem A is optimal for the paper's family.

**Proof.** Points outside the L are never traded and add equally to OPT and ALG, so drop them; set H=1.
Let F(s)= mass of {b=1, seller ≤ s}, F̄ its total, U(s)=(1−s)F(s), u=max U, s* the largest maximiser.
A fixed price between the largest seller value and 1 gets at least F̄. Buyer-offering (low buyers offer 0,
H offers s*) loses only L=∫_{s>s*}(1−s)dF. For s>s*, (1−s)F(s)≤u, so (1−s)dF ≤ u·dF/F (atoms:
u·ΔF/F(s) ≤ u·ln(F(s)/F(s−))). Hence L ≤ u·ln(F̄/F(s*)) ≤ u·ln(F̄/u), as F(s*)=u/(1−s*)≥u. With z=F̄/u:
OPT/max(ALG) ≤ 1 + L/F̄ ≤ 1 + ln z/z ≤ 1+1/e. ∎

## Computer checks
- `verify.py [n…]`: exact `Fraction` arithmetic; maximises welfare over all threshold rules passing the Lemma.
- `bruteforce.py` (floating point, HiGHS): all 2^(2n) allocations, all BIC constraints, no Lemma, n=2…6:
  agrees with `verify.py` to 8 digits. 1500 random L-shapes: max ratio 1.157, within Theorem B.
- A random hill-climb (script not included) over general m×m supports, 8 min per run. m=3: general 1.1685 and
  L-shaped 1.1680, no visible advantage. m=4: **inconclusive** (the search did not even reach values that
  L-shapes of similar size attain).

## What is left
The interval [1+1/e, e/(e−1)] = [1.3679, 1.5820]. By Theorem B a better lower bound needs a support that is
not L-shaped (several seller values and several buyer values that each face a non-trivial conditional
distribution, e.g. nested L-shapes); that is the natural next attempt. On the upper side, nothing was proved:
whether some deterministic BIC mechanism beats e/(e−1) on every distribution remains untouched.
