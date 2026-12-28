# Problem 218: Equitable tontines: uniqueness in Conjecture 7 of Milevsky and Salisbury fails without further conditions

**Source:** Milevsky and Salisbury, arXiv:1610.09384v1, Conjecture 7.

**Status:** Part. Edition v53.83.

## Answer

Not as printed (part: the uniqueness sentence only). With two cohorts there is a smooth survival law and two non-proportional price vectors that both make the natural tontine equitable. The survival law is artificial, with a strongly non-monotone hazard rate, unlike human mortality; uniqueness under Gompertz mortality or an increasing hazard rate stays open. The existence part is not addressed. The published ASTIN Bulletin version was not read.

## Further results (v53.126)

The life table can also be taken as a mixture of five Gompertz laws with almost abrupt mass deaths at a few ages, which is no realistic mortality table: with 8 people aged 65 and 2 aged 85 there are two different equitable price vectors. Uniqueness does hold when there are two cohorts of one person each. For a single Gompertz law, as in the authors' examples, the question stays open. Existence is not treated. The journal version (ASTIN Bulletin 46, 2016, doi:10.1017/asb.2016.19) assumes one survival function for everybody, as the arXiv version does. Lean checks the second example and the positive case ([OneTable.lean](OneTable.lean): `Tontine.two_prices_one_table`, `Tontine.unique_one_one`; standard axioms only).

## What Lean checks

`Tontine.conjecture7_uniqueness_false`: for every interest rate r > 0, with the standard axioms only.

## Limits

The survival law is engineered (a near-step mixture of four logistic laws); its hazard rate is strongly non-monotone, unlike human mortality and unlike the Gompertz examples of the paper. Uniqueness under Gompertz or an increasing hazard rate stays open. The existence part of the conjecture is not addressed. The published version (ASTIN Bulletin 46(3), 2016) was not read; its numbering or wording may differ.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
