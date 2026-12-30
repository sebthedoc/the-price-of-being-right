> Priority note (30 December 2026). Answered earlier by others: An anonymous preprint, "Projection tests fail for three centred Gaussian components", https://zenodo.org/records/23284191 (10 October 2026), gives a centred planar Gaussian and a mixture of three, also with positive definite covariances, that satisfy (1.7) but are not ordered in convex order, so (1.5) and (1.6) both fail (we read the paper and did not check it). Our result (29 December 2026) came later. The Lean file here formalises a different example.

# A Gaussian mixture example for the convex order conditions of Jourdain and Pagès

## 1. The question

References to Jourdain and Pagès are to *Convex comparison of Gaussian mixtures*, arXiv:2410.07958v1, with its page numbers. The journal version (J. Multivariate Anal. 209, 2025) has not been read for this note.

Let n ≥ 2, let p_1,...,p_n in (0,1) sum to 1, and let Σ, Σ_1,...,Σ_n be d × d covariance matrices. N(x,S) is the Gaussian law with mean x and covariance S, ≤cx is the convex order, and * is the transpose. Theorem 1.1 (p. 3) shows that (1.5) implies (1.6), which implies (1.7):

- (1.5): there is a positive semidefinite nd × nd matrix Γ with diagonal blocks Σ_1,...,Σ_n such that Σ ≤ (p_1 I, ..., p_n I) Γ (p_1 I, ..., p_n I)*.
- (1.6): N(0,Σ) ≤cx Σ_i p_i N(x_i,Σ_i) for all x_1,...,x_n with Σ_i p_i x_i = 0.
- (1.7): sqrt(ξ*Σξ) ≤ Σ_i p_i sqrt(ξ*Σ_i ξ) for all ξ in R^d.

The authors write (p. 2): "Even if we have not been able to exhibit an example where the necessary condition is satisfied but the sufficient condition is not, we believe that the latter is stronger than the former." There "sufficient" means the Gaussian coupling (1.5), and "necessary" means (1.7), which comes from the test functions |ξ*x|. On p. 8 they write: "As a consequence, it is very likely that (1.5) is stronger than (1.7) when n ≥ 3, even if we have not been able to provide an example where (1.7) holds but (1.5) does not in reason of the great flexibility offered by the choice of Γ in this condition".

## 2. The example and the result

Take d = 2, n = 3, p_i = 1/3. Let u_1, u_2, u_3 be unit vectors at angles 0, 120, 240 degrees, let n_i be u_i turned by 90 degrees, and for ε ≥ 0 let

    Σ_i = u_i u_i* + ε I,      Σ = (1/3 + ε) I.

Theorem.
1. (1.7) holds for every ε ≥ 0.
2. (1.5) holds if and only if ε ≥ 1/24. In particular it fails for 0 ≤ ε < 1/24.
3. (1.6) fails for 0 ≤ ε ≤ 1/3600.

For ε > 0 all of Σ, Σ_1, Σ_2, Σ_3 are positive definite. So (1.7) implies neither (1.5) nor (1.6).

We use Σ_i u_i = Σ_i n_i = 0, Σ_i u_i u_i* = Σ_i n_i n_i* = (3/2) I, and u_i·u_j = n_i·n_j = -1/2 for i ≠ j. Put s = sqrt(1+ε) and r = sqrt(ε). The positive square root of Σ_i is s u_i u_i* + r n_i n_i*.

## 3. Proof of 1: (1.7) holds

Let a_i = u_i·ξ. Then Σa_i = 0 and Σa_i² = (3/2)|ξ|². Since Σa_i = 0, the sum Σ_{i<j} a_i a_j equals -(Σa_i²)/2. Hence

    (Σ|a_i|)² = Σa_i² + 2 Σ_{i<j} |a_i a_j| ≥ Σa_i² + 2 |Σ_{i<j} a_i a_j| = 2 Σa_i² = 3|ξ|².

Now ξ*Σ_i ξ = a_i² + ε|ξ|². The triangle inequality for the three plane vectors (|a_i|, r|ξ|) gives

    Σ sqrt(a_i² + ε|ξ|²) ≥ sqrt((Σ|a_i|)² + 9ε|ξ|²) ≥ 3 sqrt(1/3 + ε) |ξ|.

Divide by 3.

## 4. Proof of 2: the exact range of (1.5)

Let Γ be admissible in (1.5) and (Z_1,Z_2,Z_3) ~ N(0,Γ). Write Z_i = a_i u_i + b_i n_i. Then E a_i² = 1 + ε and E b_i² = ε. For all real a_i,

    |Σ a_i u_i|² = Σa_i² - Σ_{i<j} a_i a_j = (3/2) Σa_i² - (Σa_i)²/2 ≤ (3/2) Σa_i²,

and the same holds with n_i. So E|Σa_i u_i|² ≤ (9/2)(1+ε) and E|Σb_i n_i|² ≤ (9/2) ε. By the triangle inequality in L², E|ΣZ_i|² ≤ (9/2)(s+r)². Hence

    trace cov((Z_1+Z_2+Z_3)/3) ≤ (s+r)²/2.                         (A)

The bound is attained. Let G be a standard Gaussian vector in R² and Z_i = Σ_i^{1/2} G. Then (1/3) Σ Σ_i^{1/2} = ((s+r)/2) I, so the covariance of the mean is ((s+r)²/4) I. With (A) this shows that for a target t I, condition (1.5) holds if and only if t ≤ (s+r)²/4. For t = 1/3 + ε this inequality reads 1/6 + ε ≤ sr. Squaring, it reads ε ≥ 1/24.

At ε = 0 the whole argument is the comparison of traces: at most 1/2 on the coupling side, against trace Σ = 2/3.

## 5. Proof of 3: (1.6) fails

Let f(z) = max_k u_k·z, a convex function with f(z+w) ≤ f(z) + f(w) and f(z) ≤ |z|. It is the gauge of a triangle. Take x_i = -u_i/4, so that Σx_i = 0. Let g be a standard Gaussian variable and m = E|g| = sqrt(2/π).

Gaussian side. For three real numbers, max - min is half the sum of the three absolute differences. Hence f(y) + f(-y) = (1/2) Σ_{k<l} |(u_k - u_l)·y|. Since |u_k - u_l| = sqrt 3, and G and -G have the same law, E f(G) = (3 sqrt 3 / 4) m. Therefore

    E f(N(0,Σ)) = sqrt(1/3 + ε) E f(G) ≥ (3/4) m.

Mixture side. N(x_i,Σ_i) is the law of x_i + s g u_i + r h n_i, where g = u_i·G and h = n_i·G are independent standard Gaussians. By subadditivity,

    f(x_i + s g u_i + r h n_i) ≤ f((g - 1/4) u_i) + (s-1)|g| + r|h|.

Because u_k·u_i is 1 for k = i and -1/2 otherwise, f(a u_i) = max(a, -a/2) = a/4 + (3/4)|a|. So

    E f((g - 1/4) u_i) = -1/16 + (3/4) E|g - 1/4|.

For t ≥ 0, symmetry gives E|g-t| = E max(|g|, t) ≤ m + t P(|g| < t) ≤ m + 2t²/sqrt(2π) ≤ m + (4/5) t². At t = 1/4 this is at most m + 1/20. Hence E f((g - 1/4) u_i) ≤ (3/4) m - 1/40, and

    E f(N(x_i,Σ_i)) ≤ (3/4) m - 1/40 + (s - 1 + r) m.

For ε ≤ 1/3600 we have s - 1 + r ≤ ε/2 + r ≤ 1/7200 + 1/60 < 1/40, and m < 1. So each component is strictly below (3/4) m, while the Gaussian side is at least (3/4) m. This contradicts (1.6).

At ε = 0 and x_i = 0 both sides equal (3/4) m. The nonzero shifts are what lowers the mixture side.

## 6. The unshifted order holds (proved on paper only)

Proposition. N(0,Σ) ≤cx (1/3) Σ_i N(0,Σ_i) for every ε ≥ 0. This statement is not part of the Lean file.

Proof. The order is preserved by convolution with N(0,εI), so take ε = 0. Let X ~ N(0, I/3), let Y have the mixture law, let H be the regular hexagon with vertices ±u_i, and let T be the gauge of X in H (the least t ≥ 0 with X in tH). Let φ be convex on R² and h(t) = (1/6) Σ_i [φ(t u_i) + φ(-t u_i)], a convex function on R.

(a) X lies on an edge of TH with endpoints Tv and Tv', so X = λTv + (1-λ)Tv' and φ(X) ≤ λφ(Tv) + (1-λ)φ(Tv'). The law of X is invariant under rotations and reflections. So, given T = t, the six edges are equally likely, and on each edge the position is symmetric about the midpoint, whence λ has mean 1/2. Therefore E φ(X) ≤ E h(T).

(b) Y is g u_i with i uniform. Since g is symmetric, E φ(Y) = E h(|g|).

(c) It remains to show E h(T) ≤ E h(|g|). Let Φ and ϕ be the standard Gaussian distribution function and density. The edges of tH have length t and distance (sqrt 3/2) t from 0, and X has density (3/(2π)) exp(-3|x|²/2). Differentiating P(X ∈ tH) gives the density of T,

    f_T(t) = 9 ϕ(3t/2) (2Φ(sqrt 3 t/2) - 1),        t > 0.

The density of |g| is 2ϕ(t). The logarithm of f_T(t)/(2ϕ(t)) is a constant, minus 5t²/8, plus log(2Φ(sqrt 3 t/2) - 1). The last term is concave, so the whole is strictly concave. It tends to -∞ at 0 and at ∞. Both densities have integral 1, so f_T - 2ϕ is negative outside an interval (a,b) and positive inside it.

(d) The means agree. E|g| = sqrt(2/π). The direction of X is uniform and independent of |X|, E|X| = sqrt(π/6), and the angular mean of the gauge of H is (3/π) ∫_{-π/6}^{π/6} (2/sqrt 3) cos θ dθ = 2 sqrt 3/π. The product is sqrt(2/π).

(e) Let ℓ be the affine function equal to h at a and b. Then (h - ℓ)(2ϕ - f_T) ≥ 0 on (0,∞). Integrating, and using equal masses and equal means, gives E h(|g|) - E h(T) ≥ 0.  ∎

Consequently, for 0 ≤ ε < 1/24 the unshifted order holds although (1.5) fails, and for 0 ≤ ε ≤ 1/3600 it holds although (1.6) fails.

## 7. What is not decided

- Whether (1.7) implies the unshifted order when there are three or more components. The example satisfies both.
- Whether (1.6) holds for 1/3600 < ε < 1/24. The bound 1/3600 is only what the estimate of section 5 gives. (For ε ≥ 1/24 it holds, by section 4 and Theorem 1.1.)
- Whether (1.6) implies (1.5).

## 8. What Lean verifies

The file MIXEX.lean (Lean 4 v4.36.0, Mathlib v4.36.0, `import Mathlib` only) has sha256

    ac9d9589253d95ff15ea264b52dd73b13cd8fd2276742d45a1b3e68ec69e9350

It has no `sorry`, no `native_decide` and no added axiom. In namespace MIXEX: `cond17` (part 1), `cond15_iff` and `cond15_target_iff` (section 4), `not_cov_ge` (failure of (1.5) for random vectors), `not_cond16` (part 3), `nondegenerate` (all parts for 0 < ε ≤ 1/3600). Section 6 is not verified in Lean.

## 9. Prior work

Jourdain and Pagès prove equivalence of the conditions in several cases, among them dimension one and commuting matrices (Theorem 1.1). Guéant, *Convex order beyond dimension one*, arXiv:2610.07404v1, proves that for two components the order N(0,Σ) ≤cx mixture is equivalent to (1.7), and that the coupling condition is then necessary (Theorems 3 and 4, Remark 11); it states that three or more components remain open (p. 27). Sections 4 and 6 together show that with three components it is not necessary.

The triangle gauge used in section 5 is a known test function: Guéant (Theorem 1) uses it to revisit a counterexample of Pinelis on one-dimensional projections (Amer. Math. Monthly 133, 2026; not read for this note). No novelty is claimed for it.

No example with (1.7) and without (1.5) or (1.6) was found in arXiv:2410.07958v1, in arXiv:2610.07404v1, or in the web searches made. Not all works citing Jourdain and Pagès were identified, and the journal version was not read; either may contain such an example.
