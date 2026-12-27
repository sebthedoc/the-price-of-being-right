# More volatility never raises the value of selling when the drift is unknown

## The question

Ekstrom and Vaicenavicius, arXiv 1509.00686v1, Section 5.1, call it an "intuitive conjecture" that the value V should be decreasing in the volatility, and prove it under a condition that fails for normal priors.

## Claim

Yes, for every prior. A price follows dS = X S dt + sigma S dW, where the drift X is unknown, independent of W, with any distribution, and the price is all that the seller sees. The best expected price that can be got by selling before a time T never rises when sigma rises. The proof writes the noisier price as the calmer one times an independent martingale and shows that, after a change of measure, the extra noise is only a random draw by the seller, which cannot help.

## Status

Paper proof written by one AI session and read by a second AI session. Not machine-checked; no human referee. The question is stated in the 2015 arXiv version; we could not read the 2016 journal version or the authors' Uppsala thesis, and the argument is short, so it may be known. We found no earlier proof. No priority is claimed.

## Theorem and proof

V(σ) is the supremum of E[S_τ] over stopping times τ ≤ T of the price filtration, where the price follows dS = XS dt + σS dW, the drift X has law μ and is independent of the Brownian motion W.

**Theorem.** For any probability μ on ℝ (no moment condition), any T > 0, S₀ > 0 and 0 < σ < σ': V(σ') ≤ V(σ),
with values in [0, ∞].

**Proof.** Take S₀ = 1 and put η = √(σ'² − σ²). Let X, W, B be independent, with B a Brownian motion, and set

- Y_t = Xt + σW_t and S_t = exp(Y_t − σ²t/2), the σ-model;
- Y'_t = Y_t + ηB_t and S'_t = exp(Y'_t − σ'²t/2).

Since (σW + ηB)/σ' is a Brownian motion independent of X, S' has the law of the σ'-model. V depends only on the law
of the price, so V(σ') = sup E[S'_τ] over stopping times τ ≤ T of S'.

1. **Factorisation.** S'_t = S_t M_t, where M_t = exp(ηB_t − η²t/2).
2. **Change of measure.** Let 𝔽 be the filtration of (X, W, B), with X known at time 0. M is a positive 𝔽-martingale,
   and τ is an 𝔽-stopping time because Y' is 𝔽-adapted. S_τ is 𝓕_τ-measurable, so optional sampling gives
   E[S'_τ] = E[S_τ M_τ] = E[S_τ M_T] = E^M[S_τ], where dP^M = M_T dP.
3. **What P^M does.** M_T depends on B only. So under P^M the pair (X, W) keeps its law and stays independent of B,
   while B gains the drift η.
4. **B is now pure randomisation.** τ = 𝒯(Y') for a stopping time 𝒯 on path space. (Take τ optional for the raw
   filtration of Y', which changes it only on a null set.) For each fixed path b, y ↦ 𝒯(y + ηb) is a stopping time of
   the filtration of y, so τ_b = 𝒯(Y + ηb) is admissible in the σ-model. B is independent of Y under P^M, and Y has
   the same law under P and P^M. By Fubini,
   E^M[S_τ] = ∫ E[S_{τ_b}] P^M(B ∈ db) ≤ V(σ). ∎

In words: the extra noise ηB enters the price as the factor M. Using M as a density turns that noise into an
independent coin, which cannot help a seller.
