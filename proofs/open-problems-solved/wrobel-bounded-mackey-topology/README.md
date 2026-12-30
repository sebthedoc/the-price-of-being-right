# Problem 300 (Part): Wrobel's Conjecture 2.3 on the bounded Mackey topology

Source: A. J. Wrobel, *Bounded topologies on Banach spaces and some of their uses in economic theory: a review*, arXiv:2005.05202v4, Conjecture 2.3, p. 5. The same text is Conjecture 1 of Wrobel, Extracta Mathematicae 35(2) (2020), 185-195, DOI 10.17398/2605-5686.35.2.185.

## The answer

Conjecture 2.3 of A. J. Wrobel (arXiv:2005.05202v4; Conjecture 1 in Extracta Math. 35(2)) asks whether the bounded Mackey topology bm(P*,P) is strictly finer than the Mackey topology m(P*,P), equivalently not a vector topology, for P = L1[0,1] and possibly for every nonreflexive Banach space P. For P = L1[0,1] the answer is yes: addition is not bm-continuous. For every nonreflexive P the answer is no: for P = l1 one has bm = m. The second fact follows quickly from Schur's theorem and classical results on bounded topologies (Banach and Dieudonné; see Cooper, Saks Spaces, I.4), and we do not regard it as new technique. Both statements are checked in Lean 4 with Mathlib, with m taken as uniform convergence on all weakly compact sets, which equals the Mackey topology by Krein's theorem (not formalised). We found no earlier statement of either answer, but the search was not exhaustive.

## Prior work

The l1 half is an observation from known theorems. By Schur's theorem and Cooper, Saks Spaces and Applications to Functional Analysis, section I.4, Proposition 4.1: if the unit ball of P* is m-compact, as it is when P has the Schur property, then bm = m at once. Wrobel's review itself cites this proposition.

Analogous dichotomies are known for related topologies (as reported in section 4 of Wrobel's review): the compact weak topology is linear exactly when the space is reflexive or Schur (González and Gutiérrez, Proc. Roy. Soc. Edinburgh 120A, 1992), and the bounded weak topology is locally convex exactly when the space is reflexive (Gómez Gil, Pacific J. Math. 110, 1984).

## What Lean checks (`Main.lean`, Lean 4.36.0 with Mathlib, namespace `BoundedMackey`)

- `L1_not_continuousAdd`, `L1_bm_lt_m`: for P = L1 on (0,1] with Lebesgue measure, addition is not bm-continuous and bm is strictly finer than m.
- `ell1_bm_eq_m`, `ell1_not_reflexive`: bm = m for P = l1, and the closed unit ball of l1 is not weakly compact.
- `conjecture_2_3`: the two answers together.

No `sorry`, `admit`, `native_decide` or added axiom; the axioms used are `propext`, `Classical.choice`, `Quot.sound`. Scalars are real and L-infinity appears as the dual of L1. Krein's theorem, which identifies the topology used in the file with the Mackey topology, is cited and not formalised.

## Not machine checked

On paper only (not machine checked): for a strongly weakly compactly generated Banach space P, bm(P*,P) is linear exactly when P is reflexive or has the Schur property.

Which nonreflexive Banach spaces give a linear bm is not classified here. Significance 2 of 5 and novelty 2 of 5 by the judgement of an independent AI reading; no human referee.
