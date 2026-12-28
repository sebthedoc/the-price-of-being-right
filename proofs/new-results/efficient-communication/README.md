# Two rounds of communication suffice in a new family of bilateral trade instances

Status: Partial result; paper proof, one case also Lean-checked; independently checked by AI agents; not refereed. The conjecture remains open.

Mao, Paes Leme and Wang (arXiv:2106.02150; ITCS 2022) conjectured that with finitely many buyer values and seller costs, finitely many rounds of their communication protocol always reach efficient trade. They proved that two rounds suffice when the buyer has two possible values. We show that two rounds suffice for any finite number of buyer values and seller costs whenever at most one seller cost lies strictly below the third-highest buyer value (for all priors). With two buyer values the condition is empty, so this contains their theorem. With three buyer values it says that at most one cost is below the lowest value. Their example that needs at least three rounds has two costs below the lowest value, so it lies outside the family. Instances with two or more costs below the third-highest value are not covered. We found no published proof of this case (searched 28 December 2026).

One case is also machine-checked in Lean, by a different argument: two seller costs l < h and any number of buyer values, where exactly two buyer values exceed h (all priors). Lean also checks that one round is not enough in an example of this case (buyer values 3, 6, 12, seller costs 0 and 4, uniform buyer prior, cost 4 with probability 1/3). The general family above is not machine-checked.

## Files

- [`PROOF.md`](PROOF.md): the theorem and its proof.
- [`Main.lean`](Main.lean): the Lean check of one case.
