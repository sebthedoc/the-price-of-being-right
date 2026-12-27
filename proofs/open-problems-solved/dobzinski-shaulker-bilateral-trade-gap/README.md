# Problem 233: Bilateral trade with correlated values: a stronger limit for deterministic mechanisms

**Source:** Dobzinski and Shaulker, arXiv:2308.09964v2, Theorem 5.13 and the introduction.

**Status:** Part. Edition v53.101.

## Question

A seller and a buyer have values for one good that are drawn from a joint distribution. The authors show that some mechanism that is Bayesian incentive compatible and individually rational always gets at least a fraction 1-1/e of the best expected welfare, and that on some distributions no deterministic one does better than a ratio approaching 1+ln2/2. They leave open how to close the gap between these two bounds.

## Answer

Part: the limit is raised from 1+ln2/2 (about 1.347) to 1+1/e (about 1.368). For every ε>0 there is a finite joint distribution of seller and buyer values on which no deterministic, Bayesian incentive-compatible, ex-post individually rational mechanism with the buyer's payment going to the seller has an approximation ratio to the optimal welfare better than 1+1/e-ε. The same holds for lotteries over such mechanisms. The gap is not closed: the upper bound is still e/(e-1) (about 1.582). No priority is claimed.

## What Lean checks

`BicGap.main` states this for deterministic mechanisms, with the model written out in the same file: for every ε>0 there are a finite joint distribution with a positive optimum on which such mechanisms exist and every one has (1+1/e-ε) times its welfare at most the optimum. No sorry; standard axioms only. Individual rationality is required for every reported pair of values.

## Not formalised

That lotteries over such mechanisms do no better follows by averaging and is not in Lean. That distributions of this L-shaped family with finite support cannot give a ratio above 1+1/e is also checked in Lean (`BicShared.lshape_upper`), with other mechanisms than in the written proof. The computer scripts are checks, not part of the proof.

## One class of distributions where the new limit is exact

For one class of finite distributions the new limit is exact. Look only at the value pairs where trade is beneficial (buyer above seller), and suppose that every seller value except the lowest one occurs with only one buyer value. Then some deterministic, Bayesian incentive-compatible, ex-post individually rational mechanism with one price paid by the buyer to the seller has an approximation ratio to the optimal welfare of at most 1+1/e, and this cannot be improved, because the examples above belong to the class. Any number of buyer values may be uncertain about the seller. So a larger lower bound needs a seller value above the lowest one that trades beneficially with at least two buyer values. The general gap between 1+1/e and e/(e-1) stays open.

Lean checks both the bound of 1+1/e for finite distributions in this class (`BicShared.shared_min_upper`) and that it cannot be improved (`BicShared.shared_min_sharp`); standard axioms only. Written by AI, checked by a second AI agent; no human referee. No priority is claimed. [Lean file](BicShared.lean). [The proof in words](SHARED_SELLER.md).

## Limits

Deterministic mechanisms and lotteries over them only. Randomised Bayesian mechanisms are not covered; on these instances they do much better. The instances are L-shaped, so a further improvement needs a different kind of distribution. Ex-post individual rationality is assumed for every reported pair of values.

## Files

- [`BicGap.lean`](BicGap.lean): the theorem and the model.
- [`BicShared.lean`](BicShared.lean): the bound and its sharpness for the class with a shared minimum seller, and the L-shape bound. Imports `BicGap`.
- [`RESULT.md`](RESULT.md): the proofs in words.
- [`SHARED_SELLER.md`](SHARED_SELLER.md), [`check_shared_seller.py`](check_shared_seller.py): the paper proof for the class with a shared minimum seller, and finite checks of it.
- [`instance.py`](instance.py), [`verify.py`](verify.py), [`bruteforce.py`](bruteforce.py): computer checks on small instances.

The proofs, the Lean files and the checks were made by AI, with a second AI agent independent of the author. Not peer reviewed. As of 27 December 2026 we found no earlier statement of this bound in arXiv, OpenAlex, Semantic Scholar and web searches, including works that cite the paper. The search is not exhaustive and we have not contacted the authors.
