# DKT Conjecture I in Lean: notes (28 December 2026)

Result: `Main.lean` proves `¬ DKT.ConjectureI`. No `sorry`, no `native_decide`, standard axioms only (`axioms.txt`).

## What is stated (please read these definitions, they are what Lean cannot check)
- `IsLaw μ m s`: probability law on [0,∞) with finite second moment, mean m, variance s.
- `meanWait F G`: E sup_{n≥0} S_n, increments V−U iid, V~G, U~F (the stationary mean wait, by Loynes; that representation is taken as the definition).
- `ConjectureI`: for all 0<b<a, va,vb≥0: sup_{F,G} E W = sup_F E W(F, constant b) + vb/(2(a−b)).
  The identification with (10.9a) of Daley, Kreinin and Trengove (1992) rests on a reading of the free scan, printed p. 209.
- `dkt_gap`: for every 0<v≤1e-9, a=1, va=v, b=(1+v)/5, some vb>0 has LHS ≥ RHS + v⁸/50, with RHS finite.

## The proof differs from the paper in the upper bound
Spitzer's identity is proved from scratch. The paper's steps 0–3 (compactness, maximiser, first-order condition, duality, localisation) are not used.
Instead: write F = αA + (1−α)B, split at b. Then α(1−a)²/(1−α) + (1−α)Var B ≤ v, where a is the mean of A.
Short gaps are dropped (monotonicity) except in the n=1 term; long-gap sums are bounded by their mean and variance, and by an exponential bound when n≤4K.
This gives H(F) ≤ H(F0) + 0.33 v⁸ for every F (paper: asymptotically 5/16 = 0.3125). The service side gives at least 0.35 v⁸, as in the paper's step 4.
The interval certificate is replaced by exact rational inequalities (`norm_num`, `linarith`) valid for all v≤1e-9.

## Gap in the paper proof?
No error found: the theorem's conclusion (DKT-I false for small v) is confirmed by an independent argument. But the paper's own steps 0–3 are NOT machine checked, so this neither certifies nor refutes them.

## Claimed in the paper, not proved here
- The three certified points v = 1/135, 1/150, 1/1000 (the Lean bounds are cruder and need v≤1e-9).
- "Every service variance σ² ≥ s²" (needs the Daley/van Leeuwaarden rare-large-service extension); only one σ² = t² is used.
- The corollary D* = H(F0) + (m/16) v^(2m−2)(1+o(1)) and general m; the excess constant 5/128 (here 1/50).
