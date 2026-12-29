# Problem 251: Is the best estimate of a spread of regression rules unique?

**Status:** Solved. Edition v53.182.

**Source:** Hansheng Jiang and Adityanand Guntuboyina, A nonparametric maximum likelihood approach to mixture of regression, [arXiv:2108.09816](https://arxiv.org/abs/2108.09816), version 2, page 4: "We do not know if Ĝ will be unique if X is of full column rank." The question is repeated in section 5.2: "We do not know if Ĝ is unique when the design matrix X is of full column rank."

*The question.* Suppose each person follows their own linear rule, and we see each input and result, with noise of known size. A standard method estimates how the rules are spread across people by picking the spread that makes the results most likely. When the inputs vary enough to tell all parts of a rule apart (full column rank), is only one spread best?

*The answer.* No, not in general. For every rule with two or more parts there is a design with one more observation than parts, in general position (any set of as many inputs as there are parts is independent), with all results equal to one particular value, for which two different spreads, and so infinitely many, are equally good. In some other designs this happens for a whole range of results: with the four inputs (1,0), (-1,0), (0,1), (0,-1) and no limit on the rules there are infinitely many best spreads whenever the first two results add to more than 2 in size and so do the last two (noise size 1). For another class of designs, with no input all zero and no limit on the rules, the best spread is unique except for results of probability zero. The class is: the inputs that are multiples of one vector, together with that vector and all other inputs being linearly independent.

*What it does not say.* Whether the best spread is unique for almost every set of results remains open for general designs, for example for inputs in general position. The results in the general position examples are special values that noisy data would hit with probability zero. None of the examples has a constant input (an intercept), the usual case in regression. Nothing is said about consistency, about unknown noise size, or about how often or how far estimates differ in practice. The authors' theorems are not affected: a best spread exists, and the fitted values are unique in every example.

*Lean.* Lean checks the examples with infinitely many best spreads: the four-row example with all results equal to 3 (and the same likelihood written with inputs (1,0), (1,0), (0,1), (0,1) and results -3, 3, -3, 3), over the plane and over a square, and the general position design with rows the unit vectors and minus their sum, for every number of parts from two upwards, for some common result between 0 and 1, over all spreads and over a cube. The noise size is 1. The statement about a whole range of results and the uniqueness theorem are proved on paper only. The files are [MIXGEN.lean](MIXGEN.lean) and [MIXREG.lean](MIXREG.lean); the proofs are in [PROOF.md](PROOF.md). The work was done and checked by AI agents and a proof assistant. No human expert has reviewed it.

*What was known before.* The source shows that without full column rank the best spread is never unique. The method of the uniqueness theorem is due to Haiyang Wang (arXiv:2609.23903, not refereed). We found no earlier answer to the question; the search, on 29 December 2026, was not exhaustive. If you know one, please tell us with the exact reference.

## Files

- [`PROOF.md`](PROOF.md)
- [`MIXGEN.lean`](MIXGEN.lean)
- [`MIXREG.lean`](MIXREG.lean)
- [`axioms.txt`](axioms.txt)
