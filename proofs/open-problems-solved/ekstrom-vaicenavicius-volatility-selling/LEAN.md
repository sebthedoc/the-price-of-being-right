# Lean proof: more volatility never raises the value of selling under unknown drift

File `Main.lean` (846 lines). Lean 4 v4.36.0 with Mathlib v4.36.0.
Source of the claim: [`RESULT.md`](RESULT.md); model from Ekström–Vaicenavicius, arXiv:1509.00686v1, §2 and §5.1.

## Status

Compiles with no errors (only deprecation and style warnings). No `sorry`, no new axioms, no `native_decide`.

    'VolSelling.value_antitone_volatility' depends on axioms: [propext, Classical.choice, Quot.sound]
    'VolSelling.rawValue_antitone_volatility' depends on axioms: [propext, Classical.choice, Quot.sound]

To check: run `lake env lean Main.lean` inside a Lean project with Mathlib v4.36.0.

## What is proven

For every law `μ` of the drift on ℝ (no moment condition), `s0 > 0`, horizon `T > 0` and `0 < σ < σ'`:

    V(σ') ≤ V(σ)      with values in [0, ∞].

This is the whole theorem of the paper note, in continuous time and for all stopping times (not a discretised or Bermudan version).

Definitions, to be compared with the source:

| Lean | meaning |
|---|---|
| `price s0 σ X W t ω` | `s0 · exp((X − σ²/2) t + σ W_t)`, the explicit solution of `dS = XS dt + σS dW`. The SDE itself is not formalised. |
| `Model P μ X W` | `X` has law `μ`; `W` is a Brownian motion (Mathlib `IsBrownianReal`: Gaussian finite-dimensional laws and a.s. continuous paths); `X` independent of the whole path of `W`; `X` and each `W_t` measurable. |
| `value P S T` | `⨆ τ, E[S_τ]` over `IsStop`: `τ ≤ T` and, for every `t`, `{τ < t}` is a.s. equal to an event of `σ(S_s, s ≤ t)`. These are the stopping times of the usual augmentation, so they include all stopping times of the source's filtration (that of `S` augmented by null sets). |
| `rawValue P S T` | the same over stopping times of the raw filtration of `S`. |

Both conventions are covered. `value_le_rawValue` gives the stronger chain `value(σ') ≤ rawValue(σ) ≤ value(σ)`.
The two models may live on different probability spaces, so the statement also shows that no choice of space matters for the comparison.

## How the proof goes (differences from the paper proof)

Same idea as the paper (extra noise `ηB`, `η² = σ'² − σ²`, becomes a change of measure and then an independent coin). Three technical changes:

1. Stopping times are first replaced by dyadic-grid ones from above, using only path continuity and Fatou (`value_le_of_grid`). Then no optional sampling theorem in continuous time is needed; the martingale property is used only at grid times (`martingale_step`).
2. The Girsanov step is proven directly (`cameron_martin`): write `b_s = R_s + (min(s,T)/T) b_T` with `R` independent of `b_T`, and tilt the single Gaussian `b_T`.
3. `B` is taken as a second copy of the Wiener law on the product space, so no extra Brownian motion has to be assumed.

## Errors found in the paper proof

None. Two points it passes over are proven here: that V depends only on the law of the price (`coord_unique`, `law_coupling`), and that a stopping time of the augmented filtration can be replaced by raw ones (step 1 above).

## Not covered

- **Existence of a Brownian motion is not proven.** The pinned Mathlib defines Brownian motion but, as far as I searched, does not construct one with continuous paths. The theorem therefore assumes a `Model`; that models exist is Wiener's classical theorem.
- The extensions listed in the paper note: time-dependent volatility, general drift processes, discounting, regime switching, power and log utilities.
- Strict decrease (false in trivial cases).
- Novelty: not re-checked here; the paper note says the published SIAM version of the source was not read.
