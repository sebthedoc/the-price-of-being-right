# Problem 241: Does the planner's failure to make social learning efficient extend to every signal law with thin tails?

**Source:** Brandl, Huang and Jain, "On the Inefficiency of Social Learning", arXiv:2602.08812v2, p. 17.

**Status:** Whole. Edition v53.128.

## The question

The authors write: "We conjecture that our Theorem 1 extends to any signal distribution whose tails at both extremes are no thicker than those of a symmetric tail-regular distribution under which learning is inefficient with full disclosure."

People act one after another on a two-valued state. Each has a private signal. A planner decides what each one sees of the past and may offer transfers that reward or charge an action. Learning is efficient if the expected number of wrong actions is finite.

## The answer

Yes. Suppose the law of private beliefs puts at most Cq mass within q of either end, and is informative. Then under any disclosure policy and any transfers below 1 in size, either the expected number of wrong actions is infinite, or the limsup of the offered transfers is 1 almost surely. Symmetry and continuity are not needed. This covers Gaussian signals.

## What is checked

Lean 4 checks the theorem `planner_impossibility` with standard axioms only ([Main.lean](Main.lean)), and `GateInstance.instance_inefficient` shows that the assumptions can all hold. The model is formalised through the planner's log-likelihood ratio, the social belief and the offered transfer. Checked by an AI session that had no part in the proof; no independent human referee.

## How we searched

On 28 December 2026: the two versions of the paper, Zenodo, hexagonmath, an arXiv query and one web search. No earlier proof found. Citing works could not be listed. We claim no priority.

## Files

- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
