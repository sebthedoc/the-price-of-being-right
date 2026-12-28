# Problem 242: Is the learning rate with asymmetric signals the slower of the two rates of persistent wrong consensus?

**Source:** Shuo Li Liu, arXiv:2612.00118v1, "Future work", p. 24.

**Status:** Whole. Edition v53.135.

## The question

The author writes: "Theorem 2 leaves the exact asymmetric rate open. Does the frontier equal the slower of the rates associated with persistent wrong consensus in the two states?"

## The answer

Yes. Take finitely many signals with full support and different laws in the two states, any prior in (0,1), any discount factor in (0,1) and n of at least 2 investors. Put c(u) = -log of the sum over signals x of P+(x)^(1-u) P-(x)^u. The frontier is the smaller of n max c(u)/(1+(n-1)u) and n max c(1-u)/(1+(n-1)u), with u in [0,1]. On every observation network and in every Nash equilibrium some investor learns no faster than this, and on the complete network every investor learns at exactly this rate. Every sequential equilibrium is a Nash equilibrium. That a sequential equilibrium exists is taken from the paper (Appendix IA.5 and Theorem 2).

## What is checked

Lean checks both bounds, including the posterior support band (the paper's Lemma 1), which it derives from Nash equilibrium with behavioural strategies. The existence of equilibrium is not checked in Lean. The theorems are `AsymRate.frontier_network`, `AsymRate.frontier_complete` and `AsymRate.frontier` ([Main.lean](Main.lean)). The route is mostly the paper's own, with the optimal tilt in place of one fixed tilt, and the Lean proof replaces several limit arguments by direct bounds. Checked by a second AI agent; not refereed. The paper proof is in [PROOF.md](PROOF.md).

## How we searched

On 28 December 2026: the paper's only version, arXiv, a web search, Zenodo, hexagonmath and OpenCitations. No earlier answer found. Semantic Scholar was not checked. We claim no priority.

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
