# Rostek and Yoon (2021), Corollary 2, and the inverse covariance condition

Article: M. Rostek and J. H. Yoon, "Exchange Design and Efficiency", Econometrica 89(6), 2021; page numbers are the journal's. Theorems A and B and both examples are Lean-checked from the first-order conditions ([`Corollary2.lean`](Corollary2.lean), [notes](Corollary2-NOTES.md)). The step from equilibrium to those conditions is not formalised. Checked by a second AI reviewer; not refereed. The related matrix class for two-asset blocks is known (factor width at most two: Boman, Chen, Parekh and Toledo, Linear Algebra Appl. 405, 2005).

## 1. In plain words

Several assets are traded by a few large traders on several separate exchanges, and an order on one exchange cannot depend on prices on another; when does the outcome equal that of one combined auction for all assets? The article answers "exactly when every pair of correlated assets shares an exchange"; the answer here is "exactly when the inverse of the covariance matrix is a sum of positive definite pieces, one for each exchange", which is a different condition in both directions.

## 2. The printed statements

Corollary 2, p. 2913 (checked against the page image):

> Suppose that 0 < |ρ_kℓ| < 1 for some k and ℓ ≠ k. When I < ∞, the following statements are equivalent: (i) Introducing any additional exchange n' is redundant; (ii) Equilibrium is ex post; (iii) For every pair of assets k' and ℓ' ≠ k' such that 0 < |ρ_k'ℓ'| < 1, there is an exchange n in which these assets are traded, that is, k', ℓ' ∈ K(n).

Example 4, p. 2913: in the market {{1,2},{2,3},{3,1}} "traders' equilibrium payoffs are the same as in the market with a single exchange for all assets". P. 2914: "Two assets per exchange suffice." and, on p. 2914, joint clearing can be matched "for any distributions of asset payoffs and endowments". Footnote 42, p. 2914: "For '(iii) implies (ii),' we select the equilibrium with symmetric price impact (i.e., λ_kℓ = λ_ℓk) whenever it exists. We have not found any parameters with which an asymmetric equilibrium exists when condition (iii) holds."

## 3. Model and first-order conditions

I ≥ 3 traders, K assets, payoffs N(δ, Σ) with Σ positive definite (the article allows semi-definite, p. 2893), common risk aversion, absorbed into Σ. Trader i holds q0^i = common part (variance σcv ≥ 0) + private part (variance σpv > 0), independent across assets with equal variances (p. 2893; footnote 15, p. 2894). Exchange h trades the assets K(h); F_h is the K × |K(h)| selection matrix; every asset is listed somewhere and may be listed twice (Definition 4, p. 2908).

Equilibrium class used here: identical across traders, linear, q_h = a_h − B_h q0 − A_h p_h, with A_h invertible and A_h + A_h' positive semi-definite (downward-sloping, footnote 16 p. 2894, footnote 55 p. 2921). A_h need not be symmetric. Price impact is Λ_h = A_h^{-T}/(I−1), the transpose of the Jacobian of inverse residual supply (eq. (30), p. 2921). The first-order condition (eq. (31), p. 2922) is, at every price in the support and every own endowment,

  (F) F_h'(δ − Σ(q0 + Σ_m F_m E[q_m | p_h, q0])) = p_h + Λ_h q_h.

"Ex post" (footnote 17, p. 2894): schedules stay optimal when all endowments are known, that is, (F) holds with the realised trades q_m in place of the expectations.

Clearing gives p_h = A_h^{-1}(a_h − B_h q̄) and q_m = B_m(q̄ − q0), with q̄ the mean endowment. Put D = Σ F_m B_m (total trade is D(q̄ − q0)), κ = (I−2)/(I−1), σ0 = (σcv + σpv/I)/(σcv + σpv) < 1, P_h = the orthogonal projector on the row space of B_h, N_h = A_h^{-T}A_h. Then E[q̄ | q0] = g(q0), affine with slope σ0 Id, the conditional variance of q̄ is a positive multiple of Id, and so E[q̄ | p_h, q0] = g + P_h(q̄ − g). No rank condition on B_h is needed. Comparing coefficients of q̄ and q0 in (F), and using B_h P_h = B_h:

  (1) A_h^{-1}B_h = F_h'ΣP_h
  (2) F_h'Σ(Id − D)P_h = N_h F_h'ΣP_h/(I−1)
  (3) F_h'Σ(Id − (1−σ0)D)(Id − P_h) = 0.

Derivation. The q̄ terms give (α) F_h'ΣDP_h = A_h^{-1}B_h − Λ_hB_h. The q0 terms give (β) F_h'Σ(Id − D(1−σ0) − σ0DP_h) = Λ_hB_h. Apply P_h on the right of (β): F_h'Σ(Id − D)P_h = Λ_hB_h; with (α) this is (1), and since Λ_h = (A_h^{-T}A_h)A_h^{-1}/(I−1) it is (2). Apply Id − P_h to (β): (3).

"Joint clearing is reproduced" means here D = κ Id (the allocation). Theorem A shows that prices then coincide too, so payoffs do; the converse (equal payoffs force equal allocation) is not claimed.

## 4. Theorem A (any market structure, any shape of price impact)

The following are equivalent.
- (a) Σ^{-1} = Σ_h F_h C_h F_h' with every C_h symmetric positive definite.
- (b) There is an equilibrium with D = κ Id.
- (c) There is an ex post equilibrium.

Every equilibrium in (b) or (c) has symmetric A_h = κC_h for such a decomposition, and prices F_h'(δ − Σq̄).

(a) ⇒ (b), (c). Take A_h = κC_h and q_h = A_h(F_h'(δ − Σq0) − p_h). Clearing gives p_h = F_h'(δ − Σq̄) and q_h = A_hF_h'Σ(q̄ − q0), so D = κ(Σ F_hC_hF_h')Σ = κ Id. In (F) with realised trades both sides equal F_h'(δ − Σq0 − κΣ(q̄ − q0)), since κ = 1 − 1/(I−1) and Λ_h = A_h^{-1}/(I−1). Given all endowments, the objective in all exchanges jointly, against residual supplies with positive definite slopes, is strictly concave, so the trades are optimal realisation by realisation, hence optimal among all schedules.

(b) ⇒ (a). D = κ Id gives Id − (1−σ0)D = cId with c > 0, so (3) gives F_h'ΣP_h = F_h'Σ. Then (2) reads F_h'Σ/(I−1) = N_hF_h'Σ/(I−1). F_h'Σ has full row rank, so N_h = Id: A_h is symmetric. By (1), B_h = A_hF_h'Σ, so D = QΣ with Q = Σ F_hA_hF_h'. Hence Q = κΣ^{-1}. A_h is symmetric, invertible and positive semi-definite, so positive definite; C_h = A_h/κ.

(c) ⇒ (a). (F) with realised trades, coefficients of q̄ and q0, gives B_h = A_hF_h'Σ and F_h'Σ(Id − D) = N_hF_h'Σ/(I−1). With D = QΣ and Σ cancelled on the right, F_h'ΣQ = (Id − N_h/(I−1))F_h'. Multiply by A_h' on the left (A_h'N_h = A_h): A_h'F_h'ΣQ = (A_h' − A_h/(I−1))F_h'. Multiply by F_h and sum: Q'ΣQ = Q' − Q/(I−1). The left side is symmetric, so (Q' − Q)(1 + 1/(I−1)) = 0, Q is symmetric, and QΣQ = κQ. If Qv = 0 and x = F_h'v, then (I−1)A_h'x = A_hx, so (I−2)x'A_hx = 0; semi-definiteness of the symmetric part gives (A_h + A_h')x = 0, hence I·A_h'x = 0 and x = 0. Every asset is listed, so v = 0. Thus Q = κΣ^{-1}, D = κ Id, and (b) ⇒ (a) applies. ∎

## 5. Theorem B (every pair of assets shares an exchange; symmetric price impacts)

Every equilibrium with symmetric price impacts has D = κ Id and is ex post. Hence one exists if and only if (a) holds.

Proof. N_h = Id. Let E = D − κ Id, W = Id − (1−σ0)D and μ = 1 − (1−σ0)κ > 0. (2) says F_h'ΣEP_h = 0, that is F_h'ΣWP_h = μF_h'ΣP_h. With (3), F_h'ΣW = μF_h'ΣP_h, so by (1) B_h = A_hF_h'ΣW/μ and D = QΣW/μ, Q symmetric as above. By the definitions of W and μ, μD − κW = D − κ Id = E, hence E = (QΣ − κ Id)W =: MW. Because P_hB_h' = B_h', (2) gives F_h'ΣEB_h' = 0, hence (A_h invertible) F_h'ΣEW'ΣF_h = 0. Every entry (k,ℓ) lies in some such block, so ΣEW'Σ = 0 and EW' = 0. Then EE' = E W'M' = 0, so E = 0. The rest is Theorem A. ∎

## 6. Consequence for Corollary 2

Every pair of assets is imperfectly correlated in both examples, with 0 < |ρ| < 1, so the hypothesis of the corollary holds.

Example A: (iii) holds, (ii) fails. K = 3, unit variances, all correlations ρ in (−1/2, −1/3), exchanges {12}, {13}, {23}. Here Σ^{-1} is a positive multiple of Id + tJ with t = −ρ/(1+2ρ) > 1: diagonal 1+t, all other entries t. At ρ = −2/5 it is (5/7)·[[3,2,2],[2,3,2],[2,2,3]]. Let Y have diagonal 1 and all other entries −1. Each 2×2 principal block of Y is positive semi-definite, so trace(YM) ≥ 0 for every sum M of positive semi-definite pair blocks. But trace(YΣ^{-1}) is a positive multiple of 3 − 3t < 0 (at ρ = −2/5: −15/7). So (a) fails.
- No ex post equilibrium exists, whatever the price impacts (Theorem A). So (ii) fails for any number of traders.
- No equilibrium with symmetric price impacts exists at all (Theorem B).

Example B: (ii) holds, (iii) fails. ρ12 = ρ23 = 1/2, ρ13 = 1/4, exchanges {12}, {23}.

Σ^{-1} = [[4/3, −2/3, 0], [−2/3, 5/3, −2/3], [0, −2/3, 4/3]] = [[4/3, −2/3], [−2/3, x]] on {12} + [[5/3 − x, −2/3], [−2/3, 4/3]] on {23}.

Both blocks are positive definite for 1/3 < x < 4/3. So there is an ex post equilibrium with the joint clearing allocation (Theorem A) although assets 1 and 3 share no exchange. At I = 4, x = 5/6: slopes A_h = (2/3)C_h, demands q_h = A_h(F_h'(δ − Σq0) − p_h), total trade (2/3)(q̄ − q0). The same works for any chain ρ13 = r², 0 < |r| < 1.

Statement (i) of the corollary is not claimed or checked here. (ii) means that an ex post equilibrium exists. Read as "every equilibrium is ex post", (ii) could hold in A only vacuously, with no equilibrium at all.

So the market of Example A does not reproduce the joint clearing allocation. More generally (paper only, not in Lean), unless one exchange holds all assets, some positive definite Σ violates (a): take Σ^{-1} = uu' + εId with every entry of u non-zero. uu' has rank one, so any positive semi-definite blocks adding to it are multiples of uu', which no proper block supports; the cone of such sums is closed, so uu' + εId is outside it for small ε.

## 7. What is not affected, and the repair

Not affected: Theorems 1 and 5 (equilibrium conditions, used here), Theorem 4 for a given equilibrium, two-asset results, and Example 4 whenever Σ^{-1} is a sum of positive definite pair blocks (for equal correlations: ρ > −1/3). Other results were not re-audited.

Repair: replace (iii) by "(iii') Σ^{-1} = Σ_h F_hC_hF_h' with every C_h positive definite". Then (ii) ⇔ (iii') for every market structure (Theorem A). (iii) is neither necessary nor sufficient for (ii). What matters is Σ^{-1}, that is partial correlations, not correlations.
