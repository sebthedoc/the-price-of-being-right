# Problem 240: Is the folding score finite for every law-invariant coherent risk measure other than the expectation?

**Source:** Huang and Wang, "Coherent risk measures and uniform integrability", arXiv:2404.03783v3, Remark A.6, p. 28. The authors write: "we could not prove s_rho < infinity for all rho != E" (rho and E written here in plain letters).

**Status:** Whole. Edition v53.125.

For a risk measure rho, the folding score s_rho is the largest ratio of rho(|X|) to the larger of |rho(X)| and |rho(-X)|, with 0/0 read as 1. The question is whether it is finite whenever rho is not the expectation.

## Answer

Yes. For every law-invariant coherent risk measure other than the expectation, the risk of |X| is bounded by a fixed multiple of the larger of the risks of X and of -X.

## What must be read with it

Lean takes two known facts as named assumptions: Kusuoka's representation of law-invariant coherent risk measures as a supremum of concave distortion measures (the form the authors quote in the remark) and subadditivity. The result is for bounded random variables, as in the appendix. The authors' Theorem 3.1 does much of the work: it bounds E|X| for a single distortion; the step added here is to split X into its positive and negative parts. A sharper constant and an extension to integrable variables are argued on paper only.

The authors' Theorem 3.1 does much of the work; the step added here is to split X into its positive and negative parts. That rho other than the expectation forces a premium over the mean is close to known results on "collapse to the mean". We claim no priority: no earlier solution found (searched 28 December 2026: the authors' copy of the journal version, two citing works listed by Semantic Scholar, mathfinlib, Zenodo, hexagonmath, arXiv, web).

Checked by an AI session that had no part in the proof; it also checked that the assumptions can all hold (NonVacuity.lean). Not refereed.

## Files

- [`Main.lean`](Main.lean): `FoldingScore.folding_bound`, `FoldingScore.folding_score_finite`, `FoldingScore.exists_ne_id`.
- [`NonVacuity.lean`](NonVacuity.lean): an example in which all assumptions hold.
- [`axioms.txt`](axioms.txt): the axiom print.
