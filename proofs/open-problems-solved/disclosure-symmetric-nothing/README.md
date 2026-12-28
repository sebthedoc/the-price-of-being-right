# Two bidders who reveal alike cannot gain

Can two bidders gain by telling the seller, in the same way, roughly what they would pay?

*Who asked.* Daniel Halpern, Gregory Kehne and Jamie Tucker-Foltz, Can Buyers Reveal for a Better Deal?, [arXiv 2106.13882](https://arxiv.org/abs/2106.13882), version 2, page 8 (also IJCAI 2022):

"Conjecture 3.3. For $v_A, v_B \sim U[0,1]$ nondisclosure maximizes expected buyer welfare for the class of all symmetric message sets which are interval partitions."

Two buyers have independent values, spread evenly between $0$ and $1$. Each tells the seller in which interval of a given partition their value lies, and both use the same partition. The seller then runs the auction that is best for the seller.

*The answer.* The conjecture is right: no such partition gives the two buyers together more than $1/6$, which is what they get if they reveal nothing.

*What it means for prices and markets.* A buyer who tells a seller something about what they would pay can sometimes gain. A buyer with a low value may be offered a lower price instead of being turned away. In an auction with two buyers this help to one is a threat to the other. The theorem says that if both speak by the same rule, and only in ranges, the two effects never leave them better off together. Saying nothing is among the best they can do.

*An example with invented figures.* Two bidders value a flat at anything between $0$ and $1$ million euros. If they reveal nothing, they gain about 166,700 euros together on average. If both say whether their value is above 250,000 or not, it is the same. If both say whether it is above 750,000 or not, they gain only about 119,800.

*The exact theorem.* Let $[0,1]$ be cut into intervals in any way, finitely or infinitely many, single points included. A buyer with value in $[a,b]$, whose rival has the value $v$ in $[c,d]$, wins if their own value is at least

$$
\max(a, b/2, v+(b-d)/2),
$$

and pays this amount. This is the auction that is best for the seller, by Myerson. The expected gain of the two buyers together is at most $1/6$, and it equals $1/6$ if nothing is revealed.

*What it does not say.* Saying nothing is not the only best rule: a single threshold of at most $1/2$ gives the same, which the authors showed. Buyers who use different partitions are another conjecture of the paper (3.2), treated in [Problem 208](https://sebthedoc.github.io/the-price-of-being-right/solved/disclosure-full-k1.html).

*Lean.* The file is [Main_full.lean](Main_full.lean), and the theorems to read are `IntervalPartition.welfare_le_one_sixth` and `IntervalPartition.isGreatest_welfare`. Lean 4.36.0 with Mathlib accepts it (28 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/disclosure-symmetric-nothing/Main_full.lean`. Lean covers every partition of $[0,1]$ into intervals, and that revealing nothing gives $1/6$. It starts from the rule of the auction stated above: that the best auction for the seller, given the two announced intervals, lets a buyer win exactly from that value on and charges it. This step is on paper (Myerson). We checked the resulting formula against a direct computation of the auction.

*Known before.* The model, the conjecture and the case of one threshold of at most $1/2$ are the work of the authors. The best auction is due to Myerson (1981).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv (version 2 is the newest), at Zenodo, at a thesis of one of the authors (2025), and at the web by title, authors and topic. We found no earlier solution. The full list of works that cite the paper could not be opened, and the thesis of another author was not opened. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
