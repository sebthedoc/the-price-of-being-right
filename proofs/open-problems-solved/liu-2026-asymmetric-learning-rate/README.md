# Problem 242: Is the learning rate with asymmetric signals the slower of the two rates of persistent wrong consensus?

**Source:** Shuo Li Liu, arXiv:2612.00118v1, "Future work", p. 24.

**Status:** Part. Edition v53.128.

## The question

The author writes: "Theorem 2 leaves the exact asymmetric rate open. Does the frontier equal the slower of the rates associated with persistent wrong consensus in the two states?"

## The answer

Yes, in a paper proof. Take finitely many signals with full support, any prior in (0,1), any discount factor in (0,1) and n of at least 2 investors. Put c(u) = -log of the sum over signals x of P+(x)^(1-u) P-(x)^u. The frontier is the smaller of n max c(u)/(1+(n-1)u) and n max c(1-u)/(1+(n-1)u), with u in [0,1].

## What is checked

Lean checks that every investor's error on the complete network decays at least at this rate, taking the paper's posterior support band (its Lemma 1) as given, and checks the last algebraic step of the upper bound. The probabilistic part of the upper bound and the existence of equilibrium are not checked in Lean. The theorems are `AsymRate.error_bound` and `AsymRate.upper_scalar` ([Main.lean](Main.lean)). The paper proof is in [PROOF.md](PROOF.md). The argument is mostly the paper's own, with the optimal tilt in place of one fixed tilt. Checked by a second AI agent; not refereed.

## How we searched

On 28 December 2026: the paper's only version, arXiv, a web search, Zenodo, hexagonmath and OpenCitations. No earlier answer found. Semantic Scholar was not checked. We claim no priority.

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
