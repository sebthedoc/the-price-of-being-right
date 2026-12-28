# Problem 245: The bound 1 + a² for local optima with limited complementarity is best possible

**Status:** Whole. Edition v53.145.

**Source:** D. Lehmann, Quality of local equilibria in discrete exchange economies, arXiv:1807.00304v4 (7 February 2020), Section 14; Journal of Mathematical Economics 88 (2020) 141-152, doi:10.1016/j.jmateco.2020.03.012. The wording was read in the arXiv version. The journal text was not compared.

*The problem, as printed.* "Can the 1 + a²-approximation for any local optimum be improved? At the moment no a-submodular economy with a
local optimum that is only a 1+a²-approximation is known, for a > 1."

(In Section 11 the author also writes: "I do not know of an economy for which the bound in Theorem 3 is sharp.")

*Answer.* The bound cannot be improved: for every a ≥ 1 and every c < 1 + a² there is a two-agent a-submodular economy with a
local optimum and an allocation of whole items worth more than c times as much. An economy with a local optimum
that is exactly a factor 1 + a² short does not exist when a > 1: no finite economy attains the bound.

*In plain words.* Items are traded one at a time until no single transfer adds value. Lehmann showed that the result is at most a
factor 1 + a² short of the best, where a measures how much items can complement each other. We give economies with
two agents whose stopping points come as close to that factor as one likes, and show that the factor itself is
never reached when a > 1.

*The exact theorem.* A valuation v (monotone, v(∅) = 0) is a-submodular, a ≥ 1, if v_W(A ∪ {x}) ≤ v_W(A) + a v_W({x}) for disjoint W, A
and x outside both, where v_W(A) = v(A ∪ W) − v(W). A total allocation f is a local optimum if no transfer of one
item from one agent to another raises the sum of their two values.

1. For every a ≥ 1 and c < 1 + a² there are two a-submodular agents, a finite set of items, a local optimum f with
   val(f) > 0 and a total allocation h with val(h) > c · val(f).
2. For a > 1, any finite number of agents and items, a local optimum f with val(f) > 0 and any fractional
   allocation y: val(y) < (1 + a²) val(f). If val(f) = 0, every fractional allocation has value 0.

The family: items t_1, ..., t_m and z, with V = m − 1 + a. Agent 1 has value V for any bundle containing z, and
otherwise the number of items, except that all m together are worth V. Agent 2 ignores z and values c ≥ 1 of the
other items at a + a²(c − 1). The local optimum gives the t_i to agent 1 and z to agent 2 (value V); swapping them
is worth V + a + a²(m − 1). The ratio 1 + (a + a²(m − 1))/(m − 1 + a) tends to 1 + a².

*What it does not say.* It does not treat the narrower classes of local optima the author asks about next (strong local optima, Pareto
optimality under all bilateral trades), nor whether many agents with non-empty bundles give a better factor, nor
the other questions of Section 14. The examples have two agents and need more and more items. For a = 1 the factor
2 is reached by the same family.

*Lean.* [Main.lean](Main.lean): `LehmannSharp.sharp` (part 1), `LehmannSharp.never_attained` (part 2), `LehmannSharp.upper_bound`
(Theorem 3 of the paper). Lean 4 with Mathlib, no `sorry`; axioms propext, Classical.choice, Quot.sound. Checked
28 December 2026 by an AI agent other than the author of the proof. Not refereed. The written proof is in [PROOF.md](PROOF.md).

*Earlier answers.* We found none (searched 28 December 2026).

## Files

- [`PROOF.md`](PROOF.md)
- [`Main.lean`](Main.lean)
- [`axioms.txt`](axioms.txt)
