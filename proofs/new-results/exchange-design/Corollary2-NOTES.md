# Lean notes: Corollary 2

`Corollary2.lean`: Lean 4 with Mathlib, exit 0, no `sorry`, no `native_decide`, no own axioms. `Corollary2-axioms.txt`: propext, Classical.choice, Quot.sound only (some style warnings remain). Run inside a Lean project with Mathlib: `lake env lean Corollary2.lean`.

## The two failures of Corollary 2
- `corollary2_iii_not_imp_ii`: correlation r in (−1/2, −1/3), exchanges {12},{23},{13}, any I ≥ 3, α > 0, δ. The hypothesis of the corollary and (iii) hold; no downward-sloping ex post profile exists (`CondII` is false).
- `corollary2_ii_not_imp_iii`: chain r, r, r² with 0 < |r| < 1, exchanges {12},{23}. An ex post profile exists; it has the joint clearing allocation and meets the Bayesian conditions for every σ and m; (iii) is false.
- `no_symmetric_equilibrium_pairs`: in the first market no Bayesian profile with symmetric slopes exists.

## General theorems (any finite sets of assets and exchanges, overlaps allowed)
`splits_of_expost` (ex post ⇒ joint, symmetric, decomposition), `splits_of_joint` (Bayesian and joint ⇒ symmetric, decomposition), `exists_of_splits` (converse, explicit profile), `joint_of_pairs` (pairs covered, symmetric ⇒ joint). For the examples: `no_splits_pairs`, `chain_splits`.

## Compared with the article and with `Exchange.lean` (card T2-63)
- Same demand form `q = a − B q0 − A p`, same price impact 1/((I−1)c) for one asset, same weight σ0 (their `h`). A slope matrix per exchange replaces `c k`; its transpose enters the price impact (eq. (30)).
- Their regression coefficient `R` is replaced by the orthogonal projector on the row space of `B` (`RowProj`; existence proved in `exists_rowProj`).
- Downward sloping: invertible slope matrix with positive semidefinite symmetric part (footnote 16, plus invertibility for the price impact).
- `CondIII` is (iii); `CondII` is (ii) read as "an ex post equilibrium exists".

## Not formalised (prose)
That equilibrium in this class is equivalent to the first-order conditions (pointwise optimisation, eq. (31); concavity of the joint ex post problem for the converse); the price impact formula; the Gaussian conditional mean behind `Ehat`; that equal allocation and prices give equal payoffs. Also not formalised: statement (i) of Corollary 2, the closed cone remark ("some Σ fails unless one exchange holds all assets"), closed markets, traders with different profiles, nonlinear equilibria. Non-symmetric, non ex post equilibria remain open.
