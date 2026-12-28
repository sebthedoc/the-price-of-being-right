# The asymmetric learning rate: proof

Question of Shuo Li Liu, arXiv:2612.00118v1, p. 24. A paper proof. Lean checks that every investor's error on the complete network decays at least at this rate, taking the paper's posterior support band (its Lemma 1) as given, and checks the last algebraic step of the upper bound. The probabilistic part of the upper bound and the existence of equilibrium are not checked in Lean. Checked by a second AI agent; not refereed. The argument is mostly the paper's own, with the optimal tilt in place of one fixed tilt.

## Answer
Yes, for every finite full-support signal alphabet, every prior in (0,1), every discount factor in (0,1) and every n ≥ 2. With c(u) = −log Σ P₊(x)^(1−u) P₋(x)^u, the frontier is min(Γ₊, Γ₋), where
Γ₊ = n max_u c(u)/(1+(n−1)u),  Γ₋ = n max_u c(1−u)/(1+(n−1)u),  u in [0,1].
Every sequential equilibrium on the complete network gives every investor exactly this rate, and no network gives all n investors more.

## Proof
Lower bound (the open half). The paper's proof of Theorem 2 bounds a unanimous transcript by nc(u)/(1+(n−1)u) at u = λ*, the maximiser of c, and weakens this to nC/(1+(n−1)m). Optimising over u instead gives Γ₊ (all minus) and Γ₋ (all plus). Mixed profiles with r plus players, tilted at u = r/n, cost nc(r/n), and concavity of c gives nc(u) ≥ min(Γ₊, Γ₋) for u in [1/n, 1−1/n]. The paper's regular-node and switching argument then applies unchanged.

Upper bound. Section 5 of the paper with I_p replaced, state by state, by J(a) = max_u [c(1−u) − ua] (for the other state c(u)). The one new input is the usual survival estimate for a finite-alphabet walk: for −D(P₊‖P₋) < a < D(P₋‖P₊), tilt P₋ to P_u ∝ P₋^(1−u)P₊^u with mean log ratio −a+ζ; the walk stays above the line with positive probability, at cost tending to J(a). J is decreasing, a+J(a) increasing, and β = (n−1)J(β) gives nJ(β) = Γ.
