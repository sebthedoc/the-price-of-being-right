# Problem 231: Risk aggregation: Conjecture 1 of Chen, Liu, Liu and Wang on quantile mixtures is false

**Source:** Chen, Liu, Liu and Wang, arXiv:2007.12338v2, Conjecture 1 (Mathematical Finance 32, 421-451; the journal text was not read).

**Status:** Whole. Edition v53.89; classification added in v53.97.

## Question

Take a law F with a decreasing density and positive weights lambda_1, ..., lambda_n that add to one, and let F^a be the law of aX when X has law F. Is every law of a sum with marginals F^(n lambda_1), ..., F^(n lambda_n) also the law of a sum with all n marginals equal to F? This is form (iii), the weakest form of the conjecture.

## Answer

Conjecture 1 of Chen, Liu, Liu and Wang is false, already in its weakest form (iii), for every n >= 2 (Lean-checked). Lean also checks a classification: for a doubly stochastic matrix Lambda and n >= 2, the inclusion of the aggregation set of F in that of Lambda F holds for all tuples F of laws with decreasing densities if and only if Lambda is a permutation matrix. A refutation of the conjecture was announced earlier by Zixuan He (Zenodo 10.5281/zenodo.24669509, 30 November 2026). That record has since been removed; we have not seen it, cannot tell whether it contains any of these results, and claim no priority.

## What Lean checks

`QuantileMixture.conjecture_iii_false`: for every n of at least 2 and all positive weights that are not all equal, form (iii) fails for a mixture F of two uniform laws. `QuantileMixture.not_subset` states the condition on F, and `QuantileMixture.F_eq_withDensity` and `QuantileMixture.density_antitone` show that F has a decreasing density. Standard axioms only.

## Which matrices keep the inclusion

The classification is `classification_decreasing`, with versions for strictly decreasing and for increasing densities. The densities in the counterexamples live on a bounded interval. The aggregation set is defined through couplings.

One strictly decreasing marginal law serves every n (`universal_witness`): with marginals that are this law scaled by positive numbers a_1, ..., a_n and by b_1, ..., b_n with the same sum, the inclusion fails whenever max b < max a. The cases with b majorised by a and max b = max a, b not a permutation of a, are not decided.

`tv_lower` gives, for a family of two-level laws, a lower bound on the total variation distance from one sum to every sum with equal marginals. It is a lower bound only.

For n = 2 and all entries of Lambda equal to 1/2 the conclusion of the paper's Proposition 2 fails; for uniform marginals and other matrices Lambda the authors' question remains open, and the classification does not answer it.

## Not formalised

The other forms (i) and (ii) and the main statement, each of which implies (iii), are therefore false too; that step is an argument by hand. The classification above covers increasing and strictly decreasing densities for doubly stochastic matrices. An example with uniform laws for n = 2 is an argument by hand, not in Lean. The paper speaks of random variables on an atomless space and Lean of couplings; that the two give the same laws is standard and not formalised.

## Limits

The methods are elementary. For the conjecture: a mixture of two uniform laws and a counting inequality. It does not touch the inequality for Value-at-Risk that the paper proves. The search for an earlier answer was not exhaustive.

## Note and archive

A short note and the Lean proof are also published as a repository of their own, [quantile-mixture-disproof](https://github.com/sebthedoc/quantile-mixture-disproof), release v1.0.0 (it does not contain the classification), archived at [doi:10.5281/zenodo.25693128](https://doi.org/10.5281/zenodo.25693128).

## Files

- [`QuantileMixture.lean`](QuantileMixture.lean)
- [`Classification.lean`](Classification.lean): the classification. Needs Mathlib only.
- [`Universal.lean`](Universal.lean): the single marginal law. Imports `Classification`.
- [`Distance.lean`](Distance.lean): the total variation bound. Imports `Classification`.

The proofs, the Lean files, the statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
