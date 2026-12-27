# Selling separately or as a bundle: a randomised lower bound of 2.2007 for one additive buyer

## Claim

For one additive buyer and independent items, there is a product distribution with finitely many items and finitely many values such that REV > 2.2007 · max{SREV, BREV}. The witness is a truthful, individually rational mechanism that sells lotteries (it is randomised). The instance is obtained from a many-items limit and is astronomically large. Compared with the lower bound 2.19 stated by Giannakopoulos and Hahn (arXiv 2609.35711v3), this is a small numerical increase for randomised mechanisms; the upper bound 2.5 and the exact ratio remain open. The authors of that paper report having seen slightly better, unpublished instances, so we claim no priority.

## Status

Partial result, computer-assisted, not peer reviewed. Written by AI and checked by a second AI agent; not machine-checked in Lean; no human referee.

## Files

- [`PROOF.md`](PROOF.md): the proof.
- [`certificate.json`](certificate.json): the numbers of the instance.
- [`verify.py`](verify.py): run `python3 verify.py certificate.json` (needs python-flint); output in [`verify_output.txt`](verify_output.txt).
