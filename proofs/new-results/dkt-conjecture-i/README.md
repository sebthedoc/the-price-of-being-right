# Daley, Kreinin and Trengove Conjecture I for the mean wait in the GI/GI/1 queue is false

The disproof for small interarrival variance is now Lean-checked by a separate argument: see [Problem 239](../../open-problems-solved/daley-kreinin-trengove-conjecture-i/README.md). The other statements below are not.

Status: Paper proof with an interval-arithmetic certificate, checked by an independent AI reviewer; not machine-checked, not refereed. We claim no priority.

Source: D. J. Daley, A. Ya. Kreinin and C. D. Trengove (1992), Conjecture I, eq. (10.9a), p. 209. [Scan](https://www.columbia.edu/~ww2040/8100F16/Daley_Kreinin_Trengove_1992.pdf#page=33).

In the GI/GI/1 queue with independent i.i.d. nonnegative interarrival and service sequences, normalize the mean interarrival time to one. Write v for the interarrival variance, rho for mean service, and D\* for the supremum of the stationary mean wait over interarrival laws with these moments and deterministic service rho. At rho = (1+v)/5, for v in {1/135, 1/150, 1/1000} and for every sufficiently small positive v, the supremum over both laws with service variance sigma² strictly exceeds D\* + sigma²/[2(1-rho)] whenever sigma² >= t², where t = (1-rho)(15/16)v⁴/(1+v)⁵. This disproves Daley, Kreinin and Trengove's Conjecture I. The excess is bounded below by (5/128 - o(1))v⁸ as v tends to zero.

Corollary, for each fixed integer m ≥ 3: at rho = (1+v)/m, the leading gain of D\* over F0(v) is (m/16)v^(2m-2) as v tends to zero, where F0(v) is the arrival law with mass v/(1+v) at 0 and mass 1/(1+v) at 1+v.

The gap is tiny: a certified lower bound of about 8·10⁻²⁰ at v = 1/135, against a mean wait of about 0.0015. It is a disproof, not a practical effect.

This is Conjecture I (equation 10.9a, the service side). It is distinct from Conjecture II (the worst arrival law for constant service), for which a disproof was announced in an unrefereed preprint (Zenodo 25017923), and from the joint two-point conjecture disproved by J. van Leeuwaarden (arXiv:2612.14595). Neither of those is our result.

Not claimed: the exact excess, optimality of the service perturbation, joint attainment, a general sharp bound.

## Files

- [`PROOF.md`](PROOF.md): the proof.
- [`REVIEW.md`](REVIEW.md): the independent review, including details that fill the short argument for the matching lower bound.
- [`independent.py`](independent.py), [`independent.out`](independent.out): the reviewer's one-sided certificate at v = 1/135, 1/150, 1/1000 (standard Python 3).
