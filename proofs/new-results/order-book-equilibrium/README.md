# A disproof of the Çetin-Waelbroeck conjecture on competition among insiders in fat-tailed limit order books

Status: Paper proof, independently checked by an AI agent; not machine-checked, not refereed..

Çetin and Waelbroeck (Frontiers of Mathematical Finance 2(1), 2023, eq. (7.33); arXiv:2003.04425v1, eq. (5.31)) conjectured that in their one-period limit order book an equilibrium with unbounded values can exist only if the number N of insiders exceeds the limit of the derivative of E[V | V > x] (published version; the arXiv version has "at least"), unless that limit equals 1. For Pareto and Student values with tail index alpha the limit is alpha/(alpha - 1) > 1, so the conjecture rules out a single insider. This is false: with one insider an equilibrium exists for Pareto values on [1, infinity) with any alpha > 1, and for symmetric atomless values with tails of order v^(-alpha), alpha > 1, which includes Student t. In the other direction, for Pareto values with 1 < alpha <= 1.0002 no equilibrium exists for any number N >= 2 of insiders; this constant is not sharp. Open: for two or more insiders, which tail indices admit an equilibrium. The later SSRN revision of the source paper was not read.

## Files

- [`RESULT.md`](RESULT.md): the proof.
- [`gate_num.py`](gate_num.py), [`gate_num.out`](gate_num.out): numerical checks, not part of the proof.
