# Undirected Shapley Network Design Price of Stability: Improved 5-Chord Lower Bound

Date: 30 December 2026
Workspace: hunter-m5-anshelevich-pos-v2
Certificate script: certify_34543.py

## 1. Summary of Findings

We searched over 4-chord, 5-chord, and 6-chord overlapping-chord gadgets (including all 4 non-isomorphic connected strictly interlaced pairings for p = 4, m = 7; all 10 for p = 5, m = 9; the 6-chord alternating-coverage analogue for p = 6, m = 11; nested variants; and higher unconditional external load thresholds H). We found and exactly certified a 5-chord gadget on 10 vertices with 9 floor edges and 5 overlapping chords that raises the lower bound on the constant Price of Stability (PoS) in undirected Shapley network design games from 9,005,268,423 / 3,817,609,580 = 2.358876211485... to 8,220,618,327 / 3,430,544,777 = 2.396301130396235...

Key exact results for the certified gadget m = 9, p = 5, chords = (0,3), (1,5), (2,7), (4,8), (6,9), H = 3:

- Asymptotic lower bound (exact rational boundary vector x_0, alpha_0, zero-float Python Fraction check):
  sup PoS >= 8,220,618,327 / 3,430,544,777 = 2.396301130396235...
- Asymptotic lower bound at strict interior witness x_1, alpha_1 (denominator D_1 = 10,000, k = 6):
  PoS(x_1, alpha_1) = 18,061 / 7,552 = 2.391551906780...
- Finite-depth strict-interior lower bound at epsilon = 1, depth t = 3, series parameter k = 6:
  PoS >= 2.371137646336... (exceeds 9,005,268,423 / 3,817,609,580, 39,745,444 / 17,025,863, 7/3, and 348/155)
- Finite-depth strict-interior lower bound at epsilon = 1, depth t = 5, series parameter k = 6:
  PoS >= 2.390328540577... (exceeds 2.39)

Comparison against prior lower bounds:

- Bilo, Caragiannis, Fanelli, and Monaco (2010/2013, peer-reviewed record): 348/155 = 2.245161290323... (gain: +0.1511398401)
- truth-mines Lean 4 finite game (posGame 8 1, Dec 2026): > 7/3 = 2.333333333333... (gain: +0.0629677971)
- truth-mines Lean 4 asymptotic supremum (Dec 2026): 39,745,444 / 17,025,863 = 2.334415823738... (gain: +0.0618853067)
- Prior hunter-m5-anshelevich-pos 4-chord record (3, 4, 4, 3): 9,005,268,423 / 3,817,609,580 = 2.358876211485... (gain: +0.0374249189)

Formalization status: all gadget inequalities (all 391 pairwise-proper chord profiles at h = 0, all 1,572 (profile, ext, h) triples for h in {1, 2}, all 786 unconditional (profile, ext) pairs at h = 3, plus the k = 6 chord-confinement inequality at both x_0 and x_1) are exhaustively checked in Python with exact fractions.Fraction arithmetic and zero floating-point operations inside the verification function. As in the prior report, no Lean 4 Mathlib build was compiled in this scratch directory; the proof structure from TruthMines/ShapleyNetworkDesignPoS transfers unchanged because H = 3 and k = 6 both satisfy the same structural requirements.

## 2. Structural Discovery: The Alternating (2, 3, 2, 3, ...) Coverage Family

All top-performing distinct-endpoint strictly interlaced gadgets share an alternating floor-edge chord coverage pattern:

- p = 2, m = 3: (0,2), (1,3), lengths (2, 2), coverage (1, 2, 1), asymptotic PoS = 348/155 = 2.2451612903...
- p = 4, m = 7: (0,3), (1,5), (2,6), (4,7), lengths (3, 4, 4, 3), coverage (1, 2, 3, 2, 3, 2, 1), asymptotic PoS = 9,005,268,423 / 3,817,609,580 = 2.3588762115... (H = 3)
- p = 5, m = 9: (0,3), (1,5), (2,7), (4,8), (6,9), lengths (3, 4, 5, 4, 3), coverage (1, 2, 3, 2, 3, 2, 3, 2, 1), asymptotic PoS = 8,220,618,327 / 3,430,544,777 = 2.3963011304... (H = 3)

By contrast, truth-mines' uniform-length p = 4 gadget (0,4), (1,5), (2,6), (3,7) has coverage (1, 2, 3, 4, 3, 2, 1) and asymptotic PoS = 39,745,444 / 17,025,863 = 2.3344158237..., and the uniform-length p = 5 gadget (0,5), (1,6), (2,7), (3,8), (4,9) reached only 2.3559522014 in our exploratory sweep.

In the winning p = 5 gadget (3, 4, 5, 4, 3), the graph H has 10 vertices V(H) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} and 14 macro-edges:

- 9 floor edges (edges 0..8): (0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (7,8), (8,9).
- 5 overlapping chord edges (edges 9..13):
  - chord 0 (edge 9): (0, 3), length 3
  - chord 1 (edge 10): (1, 5), length 4
  - chord 2 (edge 11): (2, 7), length 5
  - chord 3 (edge 12): (4, 8), length 4
  - chord 4 (edge 13): (6, 9), length 3

All 10 vertices appear exactly once as a chord endpoint, with strictly interlaced order 0 < 1 < 2 < 4 < 6 and 3 < 5 < 7 < 8 < 9.

## 3. Exact Rational Certificate for (3, 4, 5, 4, 3), H = 3

### 3.1 Exact LP-Optimal Boundary Vector (x_0, alpha_0)

Common denominator: D_0 = 4,545,338,014.

Floor numerators (edges 0..8):
  [391520790, 540069408, 639521580, 481208376, 443838400, 458977548, 586432220, 593933800, 409835892]
  Sum = 4,545,338,014 (exact sum = 1).

Chord numerators (edges 9..13):
  [630290856, 677219739, 727805448, 844863314, 795100956]
  Sum = 3,675,280,313 (W_0 = 3,675,280,313 / 4,545,338,014 = 0.808582398422...).

Attenuation numerator:
  a_0 = 1,114,793,237 (alpha_0 = 1,114,793,237 / 4,545,338,014 = 0.245260799872...).

Reduced floor, chord, and attenuation fractions:
- x_0[0] = 195760395 / 2272669007
- x_0[1] = 270034704 / 2272669007
- x_0[2] = 319760790 / 2272669007
- x_0[3] = 240604188 / 2272669007
- x_0[4] = 221919200 / 2272669007
- x_0[5] = 229488774 / 2272669007
- x_0[6] = 293216110 / 2272669007
- x_0[7] = 296966900 / 2272669007
- x_0[8] = 204917946 / 2272669007
- y_0[0] = 315145428 / 2272669007
- y_0[1] = 96745677 / 649334002
- y_0[2] = 363902724 / 2272669007
- y_0[3] = 422431657 / 2272669007
- y_0[4] = 397550478 / 2272669007
- alpha_0 = 1114793237 / 4545338014

Exact asymptotic ratio:
  PoS(x_0, alpha_0) = (1 + W_0) / (1 - alpha_0) = 8,220,618,327 / 3,430,544,777 = 2.396301130396235...

All 14 edge weights and alpha_0 are strictly positive (minimum floor weight is approximately 0.086137; minimum chord weight is approximately 0.138668). On the 15-variable Charnes-Cooper LP, 22 constraints are identically tight (2 at h = 0 and 20 at h = 1..3), spanning full rank 15 together with sum(x_0) = 1. Minimum slack across all constraints is identically 0/1.

### 3.2 Strict Interior Rational Witness (x_1, alpha_1)

Common denominator: D_1 = 10,000.

Floor numerators (edges 0..8):
  [861, 1188, 1404, 1064, 972, 1015, 1285, 1306, 905]
  Sum = 10,000 (exact sum = 1).

Chord numerators (edges 9..13):
  [1382, 1485, 1596, 1854, 1744]
  Sum = 8,061 (W_1 = 8061 / 10000 = 0.8061).

Attenuation numerator:
  a_1 = 2,448 (alpha_1 = 153 / 625 = 0.2448).

Reduced fractions:
- x_1[0] = 861 / 10000
- x_1[1] = 297 / 2500
- x_1[2] = 351 / 2500
- x_1[3] = 133 / 1250
- x_1[4] = 243 / 2500
- x_1[5] = 203 / 2000
- x_1[6] = 257 / 2000
- x_1[7] = 653 / 5000
- x_1[8] = 181 / 2000
- y_1[0] = 691 / 5000
- y_1[1] = 297 / 2000
- y_1[2] = 399 / 2500
- y_1[3] = 927 / 5000
- y_1[4] = 109 / 625
- alpha_1 = 153 / 625

Exact asymptotic ratio at epsilon = 1:
  PoS(x_1, alpha_1) = 18,061 / 7,552 = 2.391551906780...

### 3.3 Finite-Depth Lower Bounds at epsilon = 1 (x_1, alpha_1, k = 6)

Exact rational evaluations of alpha_1^t + (1 + W_1) * (1 - alpha_1^t) / (1 - alpha_1):
- t = 1: 2.050900000000
- t = 2: 2.308160320000 (exceeds 348/155 = 2.245161290323)
- t = 3: 2.371137646336 (exceeds 348/155, 7/3, 39,745,444/17,025,863, and 2.358876211485)
- t = 4: 2.386554495823
- t = 5: 2.390328540577 (exceeds 2.39)
- t = 6: 2.391252426733
- t = 8: 2.391533959827
- t = 10: 2.391550831272

For any fixed finite t and epsilon = 1, multiplying all edge weights by the single common positive integer denominator yields an explicit finite undirected Shapley network design game with strictly positive integer edge weights attaining the corresponding lower bound.

## 4. Zero-Float Verification and Chord-Confinement Check

Using exact Python fractions.Fraction arithmetic (zero floating-point operations inside verify_uniform_exact):

- Total pairwise-proper internal chord profiles: 391 (1 all-direct, 390 non-direct).
- Total pairwise-proper (profile, external) pairs: 786.
- Load model: load(prof, ex, h, e) = (1 if e < 9 else 0) + |{r : e in prof[r]}| + (h if e in ex else 0).
- h = 0 (390 non-direct profiles): each profile has a chord player r with chord_r not in prof[r] such that sum_{e in prof[r]} w_e / load(e) - y_r / (load(chord_r) + 1) is >= 0 at x_0 AND strictly > 0 at x_1 simultaneously. Passed 391/391 (1 direct + 390 deviation).
- h = 1 (786 pairs): each pair has either the external path slack or a single chord deviation slack >= 0 at x_0 AND strictly > 0 at x_1 simultaneously. Passed 786/786.
- h = 2 (786 pairs): same simultaneous check. Passed 786/786.
- h = 3 (786 pairs, unconditional): 3 * sum_{e in ex} w_e / load(e) - alpha >= 0 at x_0 AND strictly > 0 at x_1 simultaneously. Passed 786/786.
- h >= 4: follows analytically from h = 3 because for any fixed nonnegative background load b_e, the map h -> h / (b_e + h) is nondecreasing for h > 0.

Because every constraint is linear in (x, y, alpha) with fixed loads and a single shared witness choice works at both x_0 and x_1, every convex combination epsilon in (0, 1] inherits strict inequality automatically.

Chord-confinement inequality for series parameter k = 6 (4 * y_r < 5 * alpha, i.e., y_r / (6 * alpha) < 5/24 = 0.208333...):

- At x_0:
  - y_0[0] / (6 * alpha_0) = 0.094231
  - y_0[1] / (6 * alpha_0) = 0.101247
  - y_0[2] / (6 * alpha_0) = 0.108810
  - y_0[3] / (6 * alpha_0) = 0.126311 (maximum)
  - y_0[4] / (6 * alpha_0) = 0.118871
- At x_1:
  - y_1[0] / (6 * alpha_1) = 0.094090
  - y_1[1] / (6 * alpha_1) = 0.101103
  - y_1[2] / (6 * alpha_1) = 0.108660
  - y_1[3] / (6 * alpha_1) = 0.126225 (maximum)
  - y_1[4] / (6 * alpha_1) = 0.118736

Both endpoints satisfy the k = 6 inequality strictly with large margin, so by convexity every epsilon in (0, 1] satisfies it as well.

## 5. Exploratory Sweep Summary

All floating-point values below are exploratory; only (3, 4, 5, 4, 3) at H = 3 was polished and verified to an exact zero-float rational certificate above. We wrote a compiled C cutting-plane alternating witness optimizer (opt_fast.c) to screen topologies rapidly with at most 4 workers.

During the search, an unpolished float candidate on p5_34543_H4 briefly reported 2.408050560022 with three zero floor weights. Our exact Fraction check immediately rejected it as infeasible (min_h0 = -0.1097, min_ext = -0.0319), tracing the bug to a silent early return when opt_fast.c hit MAX_ROWS - 1 active cuts. We fixed that one-line bug (returning infeasible when the active cut buffer fills), recompiled, and re-ran clean searches. This confirms the value of exhaustive zero-float verification over floating-point LP outputs.

Selected exploratory results (after fixing opt_fast.c where relevant):

- p = 4, m = 7, (0,3),(1,5),(2,6),(4,7), H = 4: 2.3614272011 (Python basin-hopping, not polished)
- p = 4, m = 7, (0,3),(1,6),(2,5),(4,7), H = 3 and H = 4: 2.3518046571 (nested chords, not polished)
- p = 4, m = 7, (0,2),(1,5),(3,6),(4,7), H = 3 and H = 4: 2.3346568570 (not polished)
- p = 4, m = 8, (0,3),(1,6),(2,7),(5,8), H = 3: 2.3507006049 (not polished)
- p = 5, m = 9, (0,3),(1,5),(2,7),(4,8),(6,9), H = 3: 2.396301130396235 (exact rational verified above: 8,220,618,327 / 3,430,544,777)
- p = 5, m = 9, (0,4),(1,6),(2,7),(3,8),(5,9), H = 4 and H = 5: 2.3808706529 (not polished)
- p = 5, m = 9, (0,3),(1,6),(2,7),(4,8),(5,9), H = 4: 2.3707950212 (not polished)
- p = 5, m = 9, (0,3),(1,4),(2,7),(5,8),(6,9), H = 4: 2.3701220330 (not polished)
- p = 5, m = 9, (0,5),(1,6),(2,7),(3,8),(4,9), H = 4: 2.3559522014 (uniform length-5 chords, not polished)
- p = 6, m = 11, (0,3),(1,5),(2,7),(4,9),(6,10),(8,11), H = 4: 2.381105501124 (16,142 disjunctions; did not beat 2.3963011304 within 1,500 restarts x 4 seeds)

## 6. Open Follow-Ups

- Deeper global optimization (e.g., simulated annealing or branch-and-bound on witness choices) on p = 6, m = 11, (0,3),(1,5),(2,7),(4,9),(6,10),(8,11) and its H = 4, 5 relaxations to test whether the alternating (2, 3, 2, 3, ...) family strictly surpasses 2.40 at p = 6.
- Porting the exact (3, 4, 5, 4, 3), H = 3 rational certificate (certify_34543.py) into TruthMines/ShapleyNetworkDesignPoS for Lean 4 kernel checking.
