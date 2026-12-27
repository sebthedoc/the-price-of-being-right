# Problem 231: Risk aggregation: Conjecture 1 of Chen, Liu, Liu and Wang on quantile mixtures is false

**Source:** Chen, Liu, Liu and Wang, arXiv:2007.12338v2, Conjecture 1 (Mathematical Finance 32, 421-451; the journal text was not read).

**Status:** Whole. Edition v53.89.

## Question

Take a law F with a decreasing density and positive weights lambda_1, ..., lambda_n that add to one, and let F^a be the law of aX when X has law F. Is every law of a sum with marginals F^(n lambda_1), ..., F^(n lambda_n) also the law of a sum with all n marginals equal to F? This is form (iii), the weakest form of the conjecture.

## Answer

Conjecture 1 of Chen, Liu, Liu and Wang is false, already in its weakest form (iii), for every n >= 2 (Lean-checked). A refutation was announced earlier by Zixuan He (Zenodo 10.5281/zenodo.24669509, 30 November 2026); that record has since been removed and we have not seen its content, so we claim no priority.

## What Lean checks

`QuantileMixture.conjecture_iii_false`: for every n of at least 2 and all positive weights that are not all equal, form (iii) fails for a mixture F of two uniform laws. `QuantileMixture.not_subset` states the condition on F, and `QuantileMixture.F_eq_withDensity` and `QuantileMixture.density_antitone` show that F has a decreasing density. Standard axioms only.

## Not formalised

The other forms (i) and (ii) and the main statement, each of which implies (iii), are therefore false too; that step is an argument by hand. So are the versions for increasing and for strictly decreasing densities, and an example with uniform laws for n = 2. None of these is in Lean. The paper speaks of random variables on an atomless space and Lean of couplings; that the two give the same laws is standard and not formalised.

## Limits

The method is elementary: a mixture of two uniform laws and a counting inequality. It does not touch the inequality for Value-at-Risk that the paper proves. The search for an earlier answer was not exhaustive.

## Note and archive

A short note and the Lean proof are also published as a repository of their own, [quantile-mixture-disproof](https://github.com/sebthedoc/quantile-mixture-disproof), release v1.0.0, archived at [doi:10.5281/zenodo.25693128](https://doi.org/10.5281/zenodo.25693128).

## Files

- [`QuantileMixture.lean`](QuantileMixture.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
