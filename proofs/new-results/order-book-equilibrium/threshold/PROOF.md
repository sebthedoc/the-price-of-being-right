# Two or more insiders: the argument (computer-assisted, not Lean)

Two or more insiders (computer-assisted, not Lean). Values Pareto on [1, infinity) with tail index alpha, N insiders.

(1) With N = 2 an equilibrium exists for every alpha >= 1.84. For alpha between 1.84 and 2 the number of insiders does not exceed alpha/(alpha - 1), where the conjecture rules an equilibrium out: the conjecture also fails with competition between insiders.

(2) For every N >= 2 an equilibrium exists for every alpha >= 2.2.

(3) At alpha = 1.5 there is no equilibrium for any N >= 2, although alpha/(alpha - 1) = 3: many insiders do not restore it.

The statements rest on a paper argument (monotone envelope and Schauder for existence, iterated two-sided bounds for non-existence) and on finite computations: kernel weights in ball arithmetic, sums in double precision with error margins. They are not formalised in Lean, not refereed; checked by a second AI agent with independently written code. Numerics, not proof, put the critical tail index near 1.80 for N = 2 and near 2.07 for large N; which tail indices admit an equilibrium remains open.

The programs published here were written by the checking agent: `ver.py 1.84 0.002 2`, `ver.py 2.2 0.01 2,inf` and `non.py 1.5 0.3 0.01 4` (Python with numpy, scipy and python-flint; `ver.py` reads `cert.py`, so run it in this folder); their output is in [`certificates.out`](certificates.out). Where the text below refers to an earlier case N = 1, see the [proof for one insider](../RESULT.md).

## Setting

W ~ N(0,1), q its density. An equilibrium is F with F = A_N g, g = q∗h_F, where

A_N g(x) = g(x)/N + (1−1/N)·(1/x)∫₀ˣ g,

h_F(y) = E[V | F⁻¹(V)+W ≥ y] for y > 0, and E[V | F⁻¹(V)+W ≤ y] for y < 0.

h_F ≥ 1 and is nondecreasing, so F ≥ 1, continuous, nondecreasing. For y > 0, since F ≥ 1,

h_F(y) = H_α(F)(y) := ρ E F(y+W)^{1−α} / E F(y+W)^{−α}. (★)

For y < 0, h_F ≤ E V = ρ. Also h_F(0+) ≥ ρ.

**Lemma 1 (monotone in α).** For a fixed positive f, H_α(f) is nonincreasing in α. Proof: with X = 1/f, H = ρ(α) / (E_q X^α / E_q X^{α−1}). ρ decreases, and the ratio increases because p ↦ log E X^p is convex. ∎

This lets one computation cover a whole range of α.

## Existence

H is not monotone in F. Its monotone envelope is H*(S)(y) = sup{H_α(f)(y) : 0 < f ≤ S}. For φ_m(f) = f^{−α}(ρf−m), H*(S)(y) is the root m of ∫φ_m(min(S,m)) q(u−y) du = 0, because φ_m is maximal at f = m. Put T*_N S = A_N[q∗(H*(S)·1_{y>0})]. It is monotone and homogeneous of degree 1.

**Theorem E.** Let S be a positive nondecreasing step function with S = C/|x| on the far left and S = B·e^{cx} on the far right. Suppose T*_N S ≤ μS with μ < 1. Then an equilibrium exists for this N and every α' ≥ α.

*Proof.* Floor. Let S_ε = max(S,ε). Then H*(S_ε) ≤ (1+η)H*(S) on y ≥ 0 with η → 0 as ε → 0. The two differ only through u < −C/ε, which changes the defining integral at m by at most m·τ_ε·e^{−y²/2} with τ_ε → 0. Raising m to (1+η)m lowers the integral by at least η m^{1−α}(1+η)^{−α}. And m^α e^{−y²/2} is bounded, because H*(S) grows at most like e^{cy}. So for small ε, T*_N S_ε ≤ μ' S_ε with μ' < 1.

Invariant set. Let M = ρ/(1−μ') and k = M/ε. Let D be the continuous nondecreasing F with 1 ≤ F ≤ Z := kS_ε = max(kS, M). If F ∈ D, then h_F ≤ k·H*(S_ε) on y > 0 and h_F ≤ ρ on y < 0. Since A_N[q∗1_{y<0}] ≤ 1, T F ≤ μ'Z + ρ ≤ Z, the last step because Z ≥ M. Also TF ≥ 1 and TF is nondecreasing.

D is convex, closed and non-empty. T is continuous and compact on D (Gaussian domination, as for N = 1). Schauder gives F = TF. h_F is not constant: a constant F = λ would give h_F > ρ on y > 0 and < ρ on y < 0. So F is strictly increasing, and as for N = 1 it maps ℝ onto (1,∞). For α' > α, H*_{α'} ≤ H*_α by Lemma 1 and ρ(α') < ρ(α), so the same S works. ∎

If one S satisfies the inequality for both N = 2 and N = ∞, it does so for every N ≥ 2, since T*_N S is a convex combination of the two. That is statement (2).

## Non-existence

Let F be an equilibrium, a > 0, D = F(−a), c = 1−1/N. Suppose ℓ ≤ F/D ≤ U.

**Starting bounds.**
- ℓ = 1 on x ≥ −a (F increasing).
- ℓ = c·a/|x| on x < −a, since D ≤ average of g over [−a,0] ≤ average of g over [x,0].
- U = 1 on x ≤ −a.
- For x > −a: F(x) ≤ g(max(x,0)). Here h_F(y) ≤ ρD·P(W ≤ −y−a)^{−1/α} for y > 0 (Jensen, keeping y+W ≤ −a), and h_F ≤ ρ for y < 0.
- D ≥ ρ·c·(average of P(W<−s) over s ∈ [0,a]).

**Step.** By (★), with f = F/D (the formula has degree 1):

inf over f ∈ [ℓ,U] ≤ h_F(y)/D ≤ sup over f ∈ [ℓ,U].

Both are computed point by point: φ_m is unimodal, so the minimum is at an endpoint and the maximum at m clipped to [ℓ,U]. Applying q∗ and A_N gives new bounds. If ever ℓ > U somewhere, no equilibrium exists.

**Ranges of α.** For α ∈ [α₁,α₂], use α₂ in the lower bound and α₁ in the upper bounds (Lemma 1).

**All N ≥ 2 at once.** Take c = 1/2 in the starting bounds, and the min and max of the N = 2 and N = ∞ expressions in each step.
