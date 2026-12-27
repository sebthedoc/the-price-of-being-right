# Problem 229: Risk consistency of rating criteria: the two pooling properties are equivalent for S-distortion risk measures

**Source:** Guo, Wang, Xia and Yang, arXiv:2506.13435v2, after Theorem 5.

**Status:** Whole. Edition v53.84.

## Answer

Yes. They are equivalent with no continuity assumption on the distortion function. The same proof gives a characterisation of the distortion functions that have the property, again without continuity.

## What Lean checks

`Pooling.spm_iff_spe` and `Pooling.spm_iff_good`, the characterisation, with the standard axioms only.

## Limits

Lean states the conditionally independent sequences in de Finetti form; the passage from the sequences of the paper to that form is not formalised. Losses are taken in [0,1]; the extension to losses in (-∞, 1] is not formalised. The list of citing papers that was searched is probably incomplete.


## Files

- [`Main.lean`](Main.lean)

The statement check and the search for an earlier answer were made by AI. No human referee has examined the work.
