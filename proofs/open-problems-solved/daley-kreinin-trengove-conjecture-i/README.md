# Problem 239: Is the largest mean wait in the GI/GI/1 queue the constant-service value plus a variance term (Conjecture I of Daley, Kreinin and Trengove)?

**Source:** D. J. Daley, A. Ya. Kreinin and C. D. Trengove (1992), Conjecture I, eq. (10.9a), p. 209.

**Status:** Whole. Edition v53.123.

## Answer

No. Variability of the service times can add more to the worst mean wait than the conjectured formula allows.

Daley, Kreinin and Trengove's Conjecture I (1992, eq. (10.9a), p. 209) says that in the GI/GI/1 queue the largest mean wait, given the first two moments of interarrival and service times, equals the largest mean wait with constant service times plus var S / (2 (1 - rho) E T). This is false. Lean 4 checks, with standard axioms only, that for every 0 < v <= 1e-9 (mean interarrival time 1, interarrival variance v, mean service (1 + v)/5) some service variance gives a supremum that exceeds the conjectured value by at least v^8 / 50.

## What must be read with it

The mean wait is taken as E sup_n S_n (Loynes). The gap is extremely small: a disproof, not a practical effect. Lean proves the small-v statement by its own, more elementary upper bound. The paper's certified points v = 1/135, 1/150 and 1/1000, its upper-bound steps 0 to 3, the statement for every large enough service variance, the integer-m corollary and the constant 5/128 are not formalised and stay paper proof with interval certificate (checked by an AI reviewer). Not refereed. We claim no priority.

Conjecture I is distinct from Conjecture II (the worst arrival law for constant service), for which a disproof was announced in an unrefereed preprint (Zenodo 25017923), and from the joint two-point conjecture disproved by J. van Leeuwaarden (arXiv:2612.14595). Neither of those is our result.

**Still open:** The sharp bound at general parameters, and whether Conjecture I fails for every v > 0.

## Files

- [`Main.lean`](Main.lean): the theorems (`DKT.conjectureI_false`, `DKT.dkt_gap`).
- [`NOTES.md`](NOTES.md): definitions and what is not formalised.
- [`axioms.txt`](axioms.txt): the axiom print.
- [Paper proof and certificate](../../new-results/dkt-conjecture-i/README.md).
