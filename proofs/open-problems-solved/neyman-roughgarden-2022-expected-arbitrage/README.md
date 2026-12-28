# Paying three experts so that no group gains by an agreement

Can experts be paid so that no group of them gains by agreeing on what to say?

*Who asked.* Eric Neyman and Tim Roughgarden, Strictly Proper Contract Functions Can Be Arbitrage-Free, [arXiv 2109.01308](https://arxiv.org/abs/2109.01308), version 2 of 6 September 2021, Section 5, page 8, Question 5.2 (also at the conference AAAI 2022):

"Is there a strictly proper scoring rule that does not admit expected arbitrage?"

Several experts report chances for the same event and are paid by what they said and what happened. The payment is strictly proper if each expert, whatever the others say, expects the most from telling what they believe. It admits expected arbitrage if some group can agree on other reports such that no member expects the group as a whole to earn less, by the member's own belief, and at least one expects it to earn more. The question names no number of experts. We read it as a question about every number.

*The answer.* For three experts there is such a payment, for any number of possible outcomes. Put the three in a circle and pay each their own score minus the score of the next one. For four or more experts the question stays open.

*What it means for prices and markets.* Banks, funds and firms pay several analysts for forecasts of the same thing. A usual way is to pay each for doing better than the others. Then two analysts who disagree can both gain by handing in the same middle figure, and whoever pays gets two reports that hide what the two really think. The theorem gives a way to pay three analysts under which such a deal never looks good to all who take part in it. It also costs nothing, since the three payments always add up to zero.

*An example with invented figures.* Ann thinks that rain has a chance of $0.9$ and Ben of $0.1$, and Cleo says $0.6$. A report that gives rain the chance $r$ has the score $2r-r^2-(1-r)^2$ if it rains and $2(1-r)-r^2-(1-r)^2$ if not. Suppose first that each is paid the own score minus the mean of the two others' scores. Then Ann and Ben together get half the sum of their scores, less Cleo's score. With honest reports each of them expects the half sum to be $0.18$. If both say $0.5$ it is $0.50$ for certain, so both like the deal.

Now pay Ann her score minus Ben's, Ben his score minus Cleo's, and Cleo her score minus Ann's. Together Ann and Ben get Ann's score minus Cleo's, and Ben's report no longer counts. By her own belief Ann expects $0.18$ for the two of them if she says $0.9$, and $-0.14$ if she says $0.5$. So she does not agree.

*The exact theorem.* There are three experts and any number of outcomes. A payment rule gives each expert an amount that depends on the three reports and on the outcome. Let $s$ be the quadratic score and pay expert $i$ the amount $s(p_i)-s(p_{i+1})$, where the third is followed by the first. Then

- each expert expects strictly more from the true belief than from any other report, whatever the others report;
- if a group changes its reports and no member expects the group to get less than before, by the member's own belief, then no member expects it to get more.

The same holds for every strictly proper score $s$, and Lean has it in that form too (`cyclicRule_three_freeOfExpectedArbitrage`).

*What it does not say.* For four or more experts we know only what does not work. If each is paid the own quadratic score minus a weighted mean of the others' quadratic scores, with weights that are not negative and add up to one, some pair can always gain by an agreement. This is in Lean too. With two outcomes more is ruled out: if each expert is paid any fixed weighted sum of the quadratic scores of all the reports, with weights of any sign, and the rule is strictly proper, then with four or more experts some group can gain in expectation. Payments of another form are not ruled out. The rule for three does not treat the experts alike: it matters who comes after whom. The definition in the paper does not ask that they be treated alike. If only finitely many reports are allowed, and beliefs are restricted to the same finite set, then for any number of experts and outcomes there is a rule that is strictly proper on that set and admits no expected arbitrage within it. This is not the question asked, where every probability may be reported and believed. It shows only that no argument using finitely many reports and beliefs can prove that there is no such rule.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `exists_free_of_expected_arbitrage_m3`. The result on four or more is `linearBrierRule_admits_expected_arbitrage_ge4`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/neyman-roughgarden-2022-expected-arbitrage/Main.lean`. The two further statements are in [FourOrMore.lean](FourOrMore.lean): `linearRule_admits_expected_arbitrage` and `exists_free_on_finite_report_set` (28 December 2026, standard axioms only).

*Known before.* The question and both notions of arbitrage are the work of the authors. Their own rules leave no gain that is certain, for any number of experts, but for more than two they do admit expected arbitrage. For two experts they give the rule of own score minus the other's, so that case was known. Chen, Devanur, Pennock and Vaughan (2014) treat gains that are certain when experts also stake money. A manuscript by Jack Edwards on the question ([arXiv 2409.07046](https://arxiv.org/abs/2409.07046)) was withdrawn in November 2024.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at OpenCitations, which lists no work that cites it, at Zenodo, and at arXiv and the web by title, authors and topic. We found no earlier solution. The printed article of the conference was not opened. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
