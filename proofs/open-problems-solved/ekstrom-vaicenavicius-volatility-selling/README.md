# Problem 237: More volatility never raises the value of selling when the drift is unknown

**Source:** Ekstrom and Vaicenavicius, arXiv 1509.00686v1, Section 5.1, call it an "intuitive conjecture" that the value V should be decreasing in the volatility, and prove it under a condition that fails for normal priors.

**Status:** Whole. Edition v53.114.

## Answer

Yes, for every prior. A price follows dS = X S dt + sigma S dW, where the drift X is unknown, independent of W, with any distribution, and the price is all that the seller sees. The best expected price that can be got by selling before a time T never rises when sigma rises. The proof writes the noisier price as the calmer one times an independent martingale and shows that, after a change of measure, the extra noise is only a random draw by the seller, which cannot help. Theorem: for every law of the drift, every starting price s0 > 0, horizon T > 0 and 0 < sigma < sigma', the value at sigma' is at most the value at sigma (values in [0, infinity]).

## What Lean checks

The theorem above in continuous time, for all stopping times of the price's filtration (both the raw filtration and its usual augmentation, which bracket the source's), with no moment condition on the drift. Standard axioms only (propext, Classical.choice, Quot.sound).

## Not checked

The price is taken as the explicit solution s0 exp((X - sigma^2/2) t + sigma W_t); the stochastic differential equation itself is not formalised. The theorem is about any model with a Brownian motion W independent of X; that such a model exists (Wiener's theorem) is assumed, not proved in Lean. Strict decrease is not claimed (it fails in trivial cases), nor any extension (time-dependent volatility, discounting, other utilities).

## Status

Lean-checked. Written and checked by AI sessions; no human referee. The question is stated in the 2015 arXiv version; we could not read the 2016 journal version or the authors' Uppsala thesis, and the argument is short, so it may be known. We found no earlier proof. No priority is claimed. The authors have not been contacted.

## Files

- [`Main.lean`](Main.lean): the theorem in Lean.
- [`LEAN.md`](LEAN.md): definitions and how they compare with the source.
- [`RESULT.md`](RESULT.md): the proof in words.
