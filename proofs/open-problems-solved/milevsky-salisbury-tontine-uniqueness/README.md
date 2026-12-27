# Problem 218: Equitable tontines: the uniqueness part of Conjecture 7 of Milevsky and Salisbury is false as printed

**Source:** Milevsky and Salisbury, arXiv:1610.09384v1, Conjecture 7.

**Status:** Part. Edition v53.83.

## Answer

Not as printed (part: the uniqueness sentence only). With two cohorts there is a smooth survival law and two non-proportional price vectors that both make the natural tontine equitable. The survival law is artificial, with a strongly non-monotone hazard rate, unlike human mortality; uniqueness under Gompertz mortality or an increasing hazard rate stays open. The existence part is not addressed. The published ASTIN Bulletin version was not read.

## What Lean checks

`Tontine.conjecture7_uniqueness_false`: for every interest rate r > 0, with the standard axioms only.

## Limits

The survival law is engineered (a near-step mixture of four logistic laws); its hazard rate is strongly non-monotone, unlike human mortality and unlike the Gompertz examples of the paper. Uniqueness under Gompertz or an increasing hazard rate stays open. The existence part of the conjecture is not addressed. The published version (ASTIN Bulletin 46(3), 2016) was not read; its numbering or wording may differ.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
