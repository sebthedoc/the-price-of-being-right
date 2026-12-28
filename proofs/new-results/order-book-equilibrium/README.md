# A disproof of the Çetin-Waelbroeck conjecture on competition among insiders in fat-tailed limit order books

The disproof with one insider and the non-existence result up to 1.0002 are now Lean-checked: see [Problem 238](../../open-problems-solved/cetin-waelbroeck-competing-insiders/README.md). The other statements below are not.

Status of this folder: paper proof and computer-assisted certificates, independently checked by AI agents; not refereed.

Çetin and Waelbroeck (Frontiers of Mathematical Finance 2(1), 2023, eq. (7.33); arXiv:2003.04425v1, eq. (5.31)) conjectured that in their one-period limit order book an equilibrium with unbounded values can exist only if the number N of insiders exceeds the limit of the derivative of E[V | V > x] (published version; the arXiv version has "at least"), unless that limit equals 1. For Pareto and Student values with tail index alpha the limit is alpha/(alpha - 1) > 1, so the conjecture rules out a single insider. This is false: with one insider an equilibrium exists for Pareto values on [1, infinity) with any alpha > 1, and for symmetric atomless values with tails of order v^(-alpha), alpha > 1, which includes Student t. In the other direction, for Pareto values with 1 < alpha <= 1.0002 no equilibrium exists for any number N >= 2 of insiders; this constant is not sharp. For two or more insiders existence holds for alpha >= 1.84 (N = 2) and alpha >= 2.2 (all N), and fails at alpha = 1.5 (computer-assisted); the exact threshold is open. The later SSRN revision of the source paper was not read.

## Two or more insiders (added 28 December 2026)

Two or more insiders (computer-assisted, not Lean). Values Pareto on [1, infinity) with tail index alpha, N insiders.

(1) With N = 2 an equilibrium exists for every alpha >= 1.84. For alpha between 1.84 and 2 the number of insiders does not exceed alpha/(alpha - 1), where the conjecture rules an equilibrium out: the conjecture also fails with competition between insiders.

(2) For every N >= 2 an equilibrium exists for every alpha >= 2.2.

(3) At alpha = 1.5 there is no equilibrium for any N >= 2, although alpha/(alpha - 1) = 3: many insiders do not restore it.

The statements rest on a paper argument (monotone envelope and Schauder for existence, iterated two-sided bounds for non-existence) and on finite computations: kernel weights in ball arithmetic, sums in double precision with error margins. They are not formalised in Lean, not refereed; checked by a second AI agent with independently written code. Numerics, not proof, put the critical tail index near 1.80 for N = 2 and near 2.07 for large N; which tail indices admit an equilibrium remains open.

## Files

- [`RESULT.md`](RESULT.md): the proof.
- [`gate_num.py`](gate_num.py), [`gate_num.out`](gate_num.out): numerical checks, not part of the proof.
- [`threshold/PROOF.md`](threshold/PROOF.md): the argument for two or more insiders.
- [`threshold/cert.py`](threshold/cert.py), [`ver.py`](threshold/ver.py), [`non.py`](threshold/non.py), [`certificates.out`](threshold/certificates.out): the certificates.
