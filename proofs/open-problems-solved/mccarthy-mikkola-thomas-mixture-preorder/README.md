# Problem 235: Is a closed mixture preorder always multi-representable?

**Source:** McCarthy, Mikkola and Thomas, arXiv:2102.06898; J. Math. Econ. 97, 102538.

**Status:** Whole. Edition v53.106.

## Question

The authors study preferences on a mixture space that need not be complete. With the weak topology, a representation by a set of mixture-preserving functions (MR) implies that the graph of the preference is closed (Cl). They write: "For us, it is an open question whether Cl and MR are equivalent."

## Answer

Every closed mixture preorder has a mixture-preserving multi-representation: for mixture spaces with the weak topology, Cl is equivalent to MR, in any dimension. This answers the question left open by McCarthy, Mikkola and Thomas (arXiv:2102.06898; J. Math. Econ. 97, 102538).

## What Lean checks

The convex-set form of the statement, with the weak topology given by linear functionals, is verified in Lean 4 / Mathlib using only the standard axioms; the reduction from abstract mixture spaces (Hausner's embedding and affine extension) is standard and not formalised. The theorems are `closed_mixture_preorder_multi_representable` and `multi_representable_closed`.

## Not formalised

The reduction from abstract mixture spaces to convex sets (Hausner's embedding and affine extension) is standard and not formalised.

## Limits

Nothing is claimed about weaker continuity conditions than a closed graph. The publisher's version of the article was not read.

## Files

- [`Mixture.lean`](Mixture.lean): the theorem and its converse.
- [`RESULT.md`](RESULT.md): the proof in words.

The proof is short and elementary. We have found no earlier solution, but the literature search was not exhaustive. The proof and the Lean file were made by AI and checked by a second AI agent; no human referee has examined the work.
