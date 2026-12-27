# Uniqueness of the CARA Nash equilibrium in the Schied and Zhang liquidation game

## Claim

Schied and Zhang (arXiv 1312.7360v5, before Corollary 2.3) wrote: "It is an open question, however, whether there may be more than one Nash equilibrium for CARA utility maximization." We give a proof that there is no other: in their continuous-time model with a finite horizon and open-loop adapted strategies, for any number of agents and any risk aversions alpha_i >= 0 (they may differ), every CARA Nash equilibrium equals the deterministic equilibrium of their Theorem 2.2. W is assumed to be a Brownian motion of the filtration of the strategies.

## Status

Paper proof written by one AI session and read by a second AI session. Not machine-checked; no human referee. Some non-stochastic steps are checked in Lean 4 as separate statements with the stochastic facts as hypotheses.

The Lean file contains no game, equilibrium or Brownian motion. Its version of the bounded-rates step is a one-path analogue. It does not verify the theorem.

## Priority

The authors stated the question as open (arXiv v5, 2015). We found no published solution in a search on 27 December 2026; the journal text was not compared and most citing works were not read in full. We claim no priority.

## Not covered

Closed-loop equilibria, random drift or other price processes, infinite horizon, lambda = 0, and the analogous question of Luo and Schied for transient price impact.

## Files

- [`RESULT.md`](RESULT.md): the proof.
- [`lean/Main.lean`](lean/Main.lean): separate non-stochastic statements only.
- [`check.py`](check.py), [`check.out`](check.out): a numerical sanity check; nothing rests on it.
