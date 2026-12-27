# Problem 208: Halpern, Kehne and Tucker-Foltz: Conjecture 3.2 on the best disclosure is false; buyer surplus is at most 29/168

- **Paper:** D. Halpern, G. Kehne and J. Tucker-Foltz, *Can Buyers Reveal for a Better Deal?*, arXiv:2106.13882v2, Section 3.2, Conjecture 3.2 (p. 8); Conjecture 3.1 in the IJCAI-22 version.
- **Status:** Whole (disproof of the conjecture). Edition v53.82.

## Answer

No. P_A = {[0,1/4],[1/4,1/2],[1/2,1]} with P_B = {[0,1]} gives expected buyer welfare 265/1536 = 11/64 + 1/1536, more than the 11/64 of the conjectured profile. Beyond the conjecture, and as our own result that the paper does not state: over all pairs of finite interval partitions the welfare is at most 29/168, and 29/168 is the supremum. That these interval profiles are equilibria is the argument of the paper and is not in Lean. The symmetric conjecture (IJCAI Conjecture 3.2, arXiv 3.3, value 1/6) is not addressed.

Editions before v53.82 wrongly described Conjecture 3.2 as the bound 29/168 and called it open.

## Files

- [`Refutation.lean`](Refutation.lean): `HKTRefutation.conjecture32_false`, the three-cell profile.
- [`Complete29_168.lean`](Complete29_168.lean): `DisclosureExact29.welfare_le_29_168`, the bound 29/168 for all finite interval partitions (our own result).
- [`Main.lean`](Main.lean): the k x 1 profiles reach 29/168 - 1/(168 * 8^(k-1)), so 29/168 is the supremum (two files; no single theorem states the supremum). It also proves `conjecture_3_2_false`.
- [`FullK2.lean`](FullK2.lean), [`SharpKL.lean`](SharpKL.lean): earlier partial bounds, now superseded by 29/168. `FullK2.lean` formalizes its k x 2 argument only partly.

## Limits

- The welfare formula (eq. (1) of the paper) is the starting definition; Myerson's auction theorem and the equilibrium property are not in Lean.
- Finite interval partitions only.
- The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
