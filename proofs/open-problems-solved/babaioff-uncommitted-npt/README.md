# Problem 213 (Part): Exact Peeling Optimum for Uncommitted Buyers with No Positive Transfers (BKL EC 2012, Example 5.3)

**Paper:** Moshe Babaioff, Robert Kleinberg, and Renato Paes Leme, *Optimal Mechanisms for Selling Information*, *Proceedings of the 13th ACM Conference on Electronic Commerce (EC '12)*, pp. 92-109, DOI `10.1145/2229012.2229024`, `arXiv:1204.5519 [cs.GT]`, Open Problem 5.1 / Example 5.3.

**Status:** Part. Edition v53.132.

## The answer

In part. On Example 5.3 the largest revenue that protocols without positive transfers can approach from uncommitted buyers is R* = 1/5 + 9 rho*/5, where rho* is the only nonnegative solution of 27 rho/10 - (9/4) ln(1 + 2 rho/3) = 1/5. Numerically R* = 0.4826981285, above the 7/15 of the authors' Fig. 2 protocol. No finite protocol attains it, and every smaller revenue is attained by one. In closed form R* = -5/2 - (3/2) W_{-1}(-(9/5) e^{-17/9}). Here W_{-1} is the lower real branch of the Lambert W function.

No finite protocol attains the optimum. The gap to the full-commitment value 1/2 is about 0.0173.

## The exact theorem

In namespace BKL53 (Main.lean): example_5_3 (R* is the optimal revenue of Definition 2.4, not attained, every smaller revenue attained), height_bound (for each n the protocols of height at most n stay strictly below R*), reduction (Theorem 2.6, with quitting).

## What it does not say

Does not solve Open Problem 5.1 in general: characterising optimal protocols with no positive transfers for arbitrary contexts and deciding a target revenue algorithmically remain open.

## What Lean checks vs. what stays on paper

[Main.lean](Main.lean) (standard axioms only, no sorry) checks the statements above for all finite protocol trees. Not in Lean: that R* is transcendental (Hermite-Lindemann, on paper); the decimal value (Lean gives 0.47 < R* < 0.5); that the node-by-node value in the file equals the paper's sum over end nodes (checked by reading). Infinite protocols, positive transfers and other contexts are not covered.

## Verification

The earlier STATEMENT_CHECK.md note on an open step is superseded by Main.lean. A second search for an earlier answer on 26 December 2026 (DataCite, Zenodo, arXiv, Crossref, OpenAlex, Semantic Scholar, web) found none. No human referee has examined the results.
