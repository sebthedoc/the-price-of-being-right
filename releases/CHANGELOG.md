# Changelog

Edition history of *The Price of Being Right*. Current statements and their scope are in the monograph and in [`claims_v410.json`](claims/claims_v410.json); the new results of v41.1 are registered in [`claims_v411.json`](claims/claims_v411.json); those of v41.2 in [`claims_v412.json`](claims/claims_v412.json).

## v53.254, 2 January 2027, 08:25 UTC

Edition v53.254: New entry 304, answered in part: Hotelling's location and price game has a subgame perfect equilibrium with each firm about 0.27 from its end of the market, formally verified in Lean assuming the Dasgupta-Maskin existence theorem (a named hypothesis, not formalised). The location and the Nash equilibrium are due to Osborne and Pitchik (1987); subgame perfection is what they could not prove.

## v53.253, 2 January 2027, 08:14 UTC

Edition v53.253: Entry 303 (stable sets of constant-sum games): the six-player result for middle values now needs one condition on each pair, which holds automatically when three-player values lie between 0.48 and 0.52, and a five-player statement behind it is added. The question stays open.

## v53.252, 31 December 2026, 11:33 UTC

Edition v53.252: Entry 303 (stable sets of constant-sum games) gets further partial results: for six players with small two-player coalitions (one pattern excepted) or middle coalition values, resting on a statement about five-player games. The main question stays open and no claim of priority is made. Checked in Lean by AI agents; no person has reviewed it. No change to the counts.

## v53.251, 31 December 2026, 11:26 UTC

Edition v53.251: Three corrections of published statements on the Disagreements page (29 to 31): an omitted hypothesis in Werner (2014), Theorem 3; a missing condition on the bundles in Chiappori and Ekeland (Econometrica 1999), Theorem 3.1; and their theorem on incomplete markets (Journal of Mathematical Economics), which as amended still fails when T = L. In each case the entry says what survives. Counterexamples checked in Lean; no human expert has reviewed them.

## v53.250, 31 December 2026, 10:58 UTC

Edition v53.250: New result 24, a theorem about a model: if each new result uses k earlier ones, the number of sound results keeps pace with output when more than 1 - 1/k of the used results are checked, and sound results become a vanishing share when fewer are. Checked in Lean; earlier work is named and no claim of priority is made.

## v53.249, 31 December 2026, 09:43 UTC

Edition v53.249: New entry 303: two partial results on von Neumann-Morgenstern stable sets of constant-sum games. A stable set exists for every superadditive six-player game with nearly equal coalition values, and for five or more players one explicit finite set is stable for all games near a symmetric one. Both are checked in Lean. The question whether every superadditive constant-sum game has a stable set stays open.

## v53.248, 30 December 2026, 19:11 UTC

Edition v53.248: Problems 4, 22, 34, 206 and 217 move to answered earlier by others: other public collections held answers from 25 to 28 November 2026, found by us on 30 December (their claims, not compiled or checked by us). Problems 70 and 75 stay solved, with a narrower claim to what is ours. Our proof files are kept.

## v53.247, 30 December 2026, 18:26 UTC

Edition v53.247: Problems 2, 36, 52 and 74 move to answered earlier by others: FrontierEcon (Synth Laboratories) posted answers on 21 December 2026, found by us on 30 December (their claims; their Lean files are not checked by us). Problem 155 stays solved and names their example; problem 28 stays solved with a narrower short answer.

## v53.246, 30 December 2026, 17:02 UTC

Edition v53.246: Problems 203 and 214, which are the project monograph's own questions, are no longer counted as solved open problems; they stay listed as further results. The work totals under How the work is done are recounted to 30 December 2026.

## v53.245, 30 December 2026, 16:13 UTC

Edition v53.245: New problem 302 (math.PR, Sig 3/5, novelty 3/5): Conjecture 5.1 of Su, Guan, Zou and Hu on the separation of weak n-convex orders (arXiv:2610.37025v2) is false for every n of at least 4, and Conjecture 5.2 fails with it at m = n-2. Lean in part: n = 4 is checked in Lean; general n is a written proof.

## v53.244, 30 December 2026, 14:30 UTC

Edition v53.244: Priority corrections from the second sweep: Problems 255, 277, 280 and 286 were answered earlier by others and are no longer counted (for 277 the earlier full proof is an unmerged Lean pull request and a separate public repository). Problem 285 is narrowed and cites the earlier work. The co-author in the Problem 283 notes is corrected to A. (Anqi) Li, whose paper with Leake covers that bound completely.

## v53.243, 30 December 2026, 14:21 UTC

Edition v53.243: Lean formalisation in part of the flagship Liu, Wei and Xu disproof (Problem 276), with three facts from the literature about the correlators assumed. Problem 268 moves to "answered earlier by others" and out of the solved count; its two-outcome algorithm is kept as a further result.

## v53.242, 30 December 2026, 14:20 UTC

Edition v53.242: Priority correction after a sweep of the higher-rated later entries: Problems 289, 265, 262, 261 and 260 were answered earlier by others and are no longer counted (for 261 the source paper states the stronger bound without proof). The wording of Problems 268, 290, 269 and 266 is narrowed and the earlier work named; the general question of Problem 268 is not open. No claim of novelty is made for Problem 294. The Lean files stay as formalisations. [Release notes](RELEASE_NOTES_v53.242.md)

## v53.241, 30 December 2026, 14:05 UTC

Edition v53.241: Priority correction: the 4/3 spanning forest bound (Problem 283) and the finite free Jacobian spectrum (Problem 284) were answered earlier by others (Leake and Li; Bolívar Centeno; Hashemi and Hyun). Both move to "answered earlier by others", leave the flagship list and are no longer counted; the Lean files stay as formalisations of known results. For Puccetti and Wang (Problem 291) the headline is narrowed: the authors of the question had already observed numerically that the known conditions are not sufficient. [Release notes](RELEASE_NOTES_v53.241.md)

## v53.240, 30 December 2026, 13:50 UTC

Edition v53.240: Problem 299 (list edge-colouring, the family G_p): now checked in Lean 4, except the Pfaffian-sign step of the written reduction. Correction: p = 3 and p = 5 were already covered by Schauz's computation (arXiv:1705.00484), so the earlier statement that G_p is outside all previously known families for p >= 5 was too strong; the first case not covered by it is p = 7. An earlier draft of the written reduction is replaced by the correct version. [Release notes](RELEASE_NOTES_v53.240.md)

## v53.239, 30 December 2026, 13:33 UTC

Edition v53.239: Correction: Question 15 on hereditary convexity was answered earlier by Zhen Wang (Zenodo, 29 December 2026), about 19 hours before our release. Problem 298 moves to "answered earlier by others" and leaves the flagship list; our further results (Ball's 1-body condition, all linear images, ellipsoids) stay, now checked in Lean. Puccetti-Wang (Problem 291): Lean checks part of the result, assuming the Wang-Wang theorem, and does not solve the open problem; an unproved sentence, a wrong table entry and an incomplete reason are corrected. Problem 297 (Shapley network design): the lower bound on the price of stability, about 2.396, is now proved in Lean 4, adapted from TruthMines by tomato414941; an unsupported earlier bound and an unpublished optimality certificate are removed.

## v53.238, 30 December 2026, 13:01 UTC

Edition v53.238: Problem 254 revised (two-state potential games, Sig 3/5, novelty 3/5): the finite games follow the planner, in the L^1 sense, if and only if the planner's value derivative has no jump, now checked in Lean in both directions for the stated cost splits (25 new or kept files). The selection of paths which do not minimise is proved on paper only. That the survey's 'yes' fails was shown before (Ji Ho Bae, October 2026); what is new is the criterion. A novelty sentence about failure of selection is removed.

## v53.237, 30 December 2026, 12:18 UTC

Edition v53.237: New problem 301 (math.NA / q-fin.CP, Sig 3/5, novelty 2/5): Conjecture 2.1 of Giles and Reisinger (SIAM J. Financial Mathematics, 2012) is false for every correlation 0 < rho < 1. The boundary exponent is already in Ledger (arXiv:1303.6894), by the same wedge method; the new step bounds from below the error of any method using only the noise increments on the time grid. It concerns the error right at the boundary; the constant is very small; nothing is claimed about payoffs, weak error or complexity. Written proof only, not checked in Lean.

## v53.236, 30 December 2026, 10:47 UTC

Edition v53.236: New problem 300 (solved in part; math.FA / econ.TH, Sig 2/5), a small conjecture answered: A. J. Wrobel's Conjecture 2.3 (arXiv:2005.05202v4) on the bounded Mackey topology. For L1[0,1] it is strictly finer than the Mackey topology; for every nonreflexive space the answer is no, because the two agree for l1, which follows quickly from Schur's theorem and Cooper, Saks Spaces, I.4. Checked in Lean; Krein's theorem is cited, not formalised.

## v53.235, 30 December 2026, 00:27 UTC

Edition v53.235: New problem 299 (solved in part; math.CO, Sig 5/5): unconditional new infinite family for the List Edge-Coloring Conjecture (Vizing 1976; Bollobas and Harris 1985; Galvin 1995, JCTB 63(1), 153-158): for every odd prime p, G_p = (C_p disjoint union C_p) union (K_{p,p} - M_0) is Class 1 and satisfies AT(L(G_p)) = chi'_P(G_p) = chi'_l(G_p) = chi'(G_p) = p + 1. Proves S(G_p) = T(G_p) = -2 * Omega_p (mod p) via weighted Burnside, W(1, b) = 0 over Z (2 <= b <= p - 2), W(1, p - 1) = W(1, 1) = Omega_p, and Omega_p = (p - 1)/2 (mod p) via Jacobi complementary minors, Galois invariance, and Wilson's theorem. p = 3 and 5 were already covered by Schauz's computation (arXiv:1705.00484; corrected in v53.240); general List Edge-Coloring Conjecture remains open (including K_{50}). Audited in GATE.md (verdict PASS, ledger V-11346; exact Z[omega_p] and full G_5 enumeration verified; no Lean 4 yet); counts: 285 solved (194 in full, 91 in part; 288 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.235.md)

## v53.234, 30 December 2026, 00:08 UTC

Edition v53.234: New problem 298 (solved in part; math.PR / math.MG, Sig 5/5): disproves hereditary convexity for even C^2 log-concave measures (Question 15, label q:ce, of Cordero-Erausquin and Eskenazis, arXiv:2506.16941v1; cited as Question 16 in Armeniakos and Ulivelli, arXiv:2602.23350v2), even modulo GL_n(R), via Ball's 1-body ellipsoid obstruction (Theorem 1). Corollary 2 proves W(x, y) = (eps/2)(x^2 + y^2) + x^p + y^p fails for every even p >= 4, eps >= 0, and S in GL_2(R), with exact rational gap 62/169 > 0 (p = 6), 20502/66049 > 0 (p = 8), smooth full-support witness +0.25796059709236 > 0 (converged 60-dps gap +0.2579605970924689958... > 0), and compact C^inf_+ ellipse witness +0.261158786514765 > 0. Does not disprove the original (B)-conjecture itself (note OpenAI's 23 September 2026 preprint and Lean 4 formalization Family 091, github.com/openai/math, deriving the scalar-dilation (B)-conjecture without touching hereditary convexity). Audited in GATE.md (verdict PASS, ledger V-11345; no Lean 4 yet); counts: 284 solved (194 in full, 90 in part; 287 entries, 28 disagreements unchanged). Correction (30 December 2026): Question 15 was answered earlier by Zhen Wang (doi:10.5281/zenodo.25739671). [Release notes](RELEASE_NOTES_v53.234.md)

## v53.233, 29 December 2026, 23:57 UTC

Edition v53.233: New problem 297 (solved in part; cs.GT / econ.TH, Sig 5/5): improves the constant lower bound on the Price of Stability of general multi-source undirected Shapley network design games to sup PoS >= 8,220,618,327 / 3,430,544,777 = 2.396301130396235... via the 10-vertex alternating-coverage 5-chord gadget p5_34543 (m = 9, p = 5, chords (0,3),(1,5),(2,7),(4,8),(6,9), H = 3, k = 6), with strict interior witness 18,061 / 7,552 = 2.391551906780... (D_1 = 10,000), and finite-depth bounds PoS(G(3, 1)) >= 9,262,256,431 / 3,906,250,000 = 2.371137646336 and PoS(G(5, 1)) >= 3,647,351,899,074,529 / 1,525,878,906,250,000 = 2.390328540577... Exceeds Bilo, Caragiannis, Fanelli, and Monaco (348/155) and TruthMines by tomato414941 (39,745,444/17,025,863). The general O(1) upper bound conjecture remains open. Audited in GATE.md (verdict PASS, ledger V-11344; certify_34543.py included; no Lean 4 yet); counts: 283 solved (194 in full, 89 in part; 286 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.233.md)

## v53.232, 29 December 2026, 23:48 UTC

Edition v53.232: New problem 296 (solved in part; q-fin.RM / math.ST, Sig 4/5; Fissler, Frongillo, Hlavinova, and Rudloff 2021, Electron. J. Statist. 15(1), arXiv:1910.07912v2, Remark 4.17, p. 27): resolves the exhaustive and expected-C^2 selective parts in the negative for all alpha in (0, 1) on M_+^{C^infty}, M_{inc,cont}, and M_{alpha,inc}. Theorem 1 proves unconditional exhaustive non-elicitability (with M-finite scores) using a C^infty flat-topped symmetric density and a matched Gaussian witness with Theorem 3.5 of Fissler et al. (2021); Theorem 2 rules out expected-C^2 strictly M-consistent selective scoring functions via local invariance, an invertible 2 x 2 smooth matrix, and Clairaut cancellation. Propositions 1-2 prove non-convexity of M_{1/2,inc} and length right-continuity; Propositions 3-4 record M_{sym,uni} (with exact Winkler score gap I_tail/2 = 0.844681995193463 > 0) and fiber-wise elicitability. Unrestricted selective non-elicitability for arbitrary measurable scores remains open. Audited in GATE.md (verdict PASS, ledger V-11343; no Lean 4 yet); counts: 282 solved (194 in full, 88 in part; 285 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.232.md)

## v53.231, 29 December 2026, 23:32 UTC

Edition v53.231: New problem 295 (solved in part; math.CO, Sig 5/5; P. Erdos and A. Gyarfas 1995/1997; recent reference extended: F. Ma 2026, arXiv:2612.42014v1): under the linear degree-deficit hypothesis Z(G) <= n / 200 of Ma Theorem 1.4(ii), tightens the explicit girth threshold from 5000 log log n to 720 log log n (6.94x) for a power-of-two cycle, 1010 log log n for [t^7, t^8], and 1300 log log n for [t^9, t^10], with the corollary that every edge set hitting all cycles of length < 720 log log n in a delta(G) >= 3 counterexample has size > n / 400. Transparently distinguishes the linear degree-deficit regime Z(G) <= n / 200 from constant-girth sublinear-defect theorems (hexagon:2612.07229v1, Ma Theorem 1.4(i)) and cites Dec 2026 Zenodo deposits (Devine n <= 71, Voskresenskii f(5) <= 378 and f(6) <= 8980, Kwok). Exact C search covers 36,675 graphs at n = 24..100 with zero counterexamples. Audited in GATE.md (verdict PASS, ledger V-11342; no Lean 4 yet); counts: 281 solved (194 in full, 87 in part; 284 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.231.md)

## v53.230, 29 December 2026, 23:15 UTC

Edition v53.230: New problem 294 (solved in part; math.CO, Sig 5/5; M. Behzad 1965, V. G. Vizing 1968; recent reference analyzed: E. Zhu, R. Su, and C. Liu 2026, arXiv:2612.22113v2): for every integer 7 <= D <= 12 and every finite simple graph G with Delta(G) <= D, mad(G) < min(5, (6D - 6)/(D + 1)) implies chi''(G) <= D + 2; in particular, D = 7 and mad(G) < 9/2 = 4.5 imply chi''(G) <= 9 (versus classical sqrt(14) = 3.7417). Strictly superseded for D >= 13 by Borodin, Kostochka, and Woodall (1997), Woodall (2010), and Isobe, Zhou, and Nishizeki (2007). At D = 7, {G : Delta(G) <= 7, mad(G) < 9/2} is incomparable with 3-degenerate graphs with Delta(G) <= 7. Audited in GATE.md (verdict PASS, ledger V-11341; no Lean 4 yet); counts: 280 solved (194 in full, 86 in part; 283 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.230.md) Priority note (v53.242), Problem 294: wording narrowed; see the release notes of v53.242.

## v53.229 (29 December 2026, 22:36 UTC)
- Problem 293 (`part`, `math.CO`, Sig 5/5): `rota-basis-conjecture` (G.-C. Rota 1989; R. Huang and G.-C. Rota, Discrete Math. 128 (1994), 225-236; primary reference extended: E. Ercan, arXiv:2612.11180v1, Section 14). Theorem 1 extends Ercan's Section 14 pivot argument at residue characteristic 2 to tuples with one valuation-1 singular basis `B_1` of full-support mod-2 right kernel (new in composite odd ranks `n <= 121` and `n = q + 2` for odd primes `q == 1 mod 3`, and in prime odd ranks without good reduction at `p`). Lemma 2 gives an integral representation of rank-n whirls `W^n` (`det(R) = 2`, spanning trees `det +-1`). Corollary 3 is framed strictly as an illustrative alternative proof for whirls (`t in {0, 1, n - 1, n}`), since whirls and their parallel extensions are transversal and strongly base-orderable (already resolved unconditionally by Davies and McDiarmid 1976 and Wild 1994). Section 4 proves a Laplace obstruction for valuation-1 matrices. Audited in `GATE.md` (verdict `PASS`, ledger `V-11340`); no Lean 4 yet. Counts: 282 entries = 279 solved (194 whole, 85 part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

## v53.228 (29 December 2026, 22:07 UTC)
- Problem 292 (`part`, `math.CO`/`math.PR`, Sig 5/5): `kislitsyn-fredman-linial-one-third-two-thirds` (S. S. Kislitsyn 1968, M. L. Fredman 1976, N. Linial 1984; benchmark upgraded: M. Aires, S. H. Chan, I. Pak, and G. Panova, arXiv:2609.30888v2, Theorem 1.3). Elementary, certificate-free exponential tightening of Theorem 1.3 for all `D >= 2` (`eta_D' = 1 / (33 (D + 1) M_D) > 1 / (66 (D + 1) 4^(D - 1))`, replacing `(D + 1)^(-3(D + 1)) / 12`), with `D = 2` Case C degree-saturation supplement and sharper worst-case fiber remark `2^(2D - 4)`. Transparently discloses December 2026 Hexagon Math computer-assisted preprints (`hexagon:2612.01981`, `hexagon:2612.02085`, `hexagon:2612.03278`). Audited in `GATE.md` (verdict `PASS`, ledger `V-11339`); `verify_theorem13_upgrade.py` included; no Lean 4 yet. Counts: 281 entries = 278 solved (194 whole, 84 part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

## v53.227 (29 December 2026, 21:23 UTC)
- Problem 291 (`part`, `q-fin`/`math.PR`, Sig 5/5): `puccetti-wang-bounded-unimodal-cm` (Giovanni Puccetti and Ruodu Wang, Statistical Science 30(4):485-517, 2015, arXiv:1512.03232, Section 5, Open Question (i)). Lemma 1 universal 3-variable dual witness `Phi_{a,b,L}`, exact rational interior-mean non-3-CM counterexamples `F_1, F_2, f_3` (all satisfying Wang 2015 shifted norm inequalities `N_3`), Theorem 2 exact iff for `(1 - p) U([0, 1]) + p delta_m`, and Proposition 3 constructive sufficient condition for `(1 - p) U([0, 1]) + p U([s, t])`. Audited in `GATE.md` (verdict `PASS`, ledger `V-11338`); `verify_exact.py` included; no Lean 4 yet. Counts: 280 entries = 277 solved (194 whole, 83 part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

## v53.226 (29 December 2026, 20:14 UTC)
- Problem 290 (`part`, `q-fin`/`math.PR`, Sig 5/5): `wang-uniform-convex-body-complete-mixability` (Ruodu Wang, Probability Surveys 12:13-32, 2015, arXiv:1411.6190, Section 2.5, Open Problem 5). New non-centrally-symmetric 3-CM planar convex body families via a Slice-Coupling Theorem (Corollary 1: trapezoids, parallel-midline pentagons, parallel-midline hexagons; Corollary 2: curved non-symmetric concave-width family with `r >= 1/3`, sharply `r >= 1 - 1/(3 mu)`). Audited in `GATE.md` (verdict `PASS`, ledger `V-11337`); no Lean 4 yet. Counts: 279 entries = 276 solved (194 whole, 82 part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

## v53.225, 29 December 2026, 19:56 UTC

Edition v53.225: New problem 289 (solved in part; math.CO/math.PR, Sig 5/5; Behzad Mehrdad 2026, arXiv:2611.02191v1, Conjecture 1.1 p. 2): Theorem A proves G(d) >= sqrt(D(d)) exp(-8 n log n) >= sqrt(D(d)) exp(-16 n log(2 + M/n)) for p_0 := min_{i != j} 2 w_{ij}*(1 - w_{ij}*) >= 200 (log n) / sqrt(n) (n >= 50,318,499), removing both the extra log n factor of Theorem 1.2 and the 1/delta factor of Theorem 1.3 (Theorem 9.7) down to M of order n^{3/2} log n. Minor cosmetic PDF-extraction remark noted (LaTeX source line 552 puts prod_v (1 + d_v) in the denominator; Theorem A itself is unaffected). Audited in GATE.md (verdict PASS, ledger V-11336; no Lean 4 yet); counts: 275 solved (194 in full, 81 in part; 278 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.225.md) Priority note (v53.242), Problem 289: answered earlier by others.

## v53.224, 29 December 2026, 19:53 UTC

Edition v53.224: New problem 288 (solved in full; disproof; math.OC, Sig 4/5; Vitali Pirau and Roland Hildebrand 2026, arXiv:2612.13010v1, Theorem 2 eq. (12) and Section 4.1 p. 14): exact analytic disproof of Chares's conjecture for the scaled universal barrier kappa(p) U_p on the 3D p-norm cone P_{p,2} for every p in (1, inf) \ {2}. The script verify_chares.py interval-certifies p = 3/2, w = (5, 4, 0), h = (1, 1, 0) with R in [0.75146793514537, 0.75534508824955] > 3/4 (p = 3 and 4 return INCONCLUSIVE at n_left = 2400). A separate prior disproof in the literature concerned the 3D power cone, a different cone from P_{p,2}. Audited in GATE.md (verdict PASS, ledger V-11335; no Lean 4 yet); counts: 274 solved (194 in full, 80 in part; 277 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.224.md)

## v53.223, 29 December 2026, 19:40 UTC

Edition v53.223: New problem 287 (solved in part; math.CO, Sig 5/5; Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, and Stephan Thomasse 2026, arXiv:2612.27179v1, Conjecture 1): proves polynomial clique aggregation for (K_a + K_b)-free graphs (Theorem 1) and uniformly strong aggregation for (K_1 + K_b)-free graphs (Theorem 2), outside all frameworks in arXiv:2612.27179v1 when max(a, b) >= 3. Audited in GATE.md (verdict PASS, ledger V-11334; no Lean 4 yet); minor prose typo in original report Lemma parenthetical (x < a -> x < a - 1) corrected in PROOF.md. Conjecture 1 remains open; counts: 273 solved (193 in full, 80 in part; 276 entries, 28 disagreements unchanged). [Release notes](RELEASE_NOTES_v53.223.md)

## v53.222, 29 December 2026, 19:36 UTC

Edition v53.222: New problem 286 (solved in part; math.CO, Sig 4/5; Ilias S. Kotsireas, Huaning Liu, and Arne Winterhof 2026, arXiv:2611.31067v1, Conjecture 10, p. 13): explicit length-38 ternary Legendre pair (found in 164.29 s on one M4 core by mitm_u19_v2.c, seed 777), exact compositions (12, 13, 13), difference counts (24, 26, 26), PAF(A, s) + PAF(B, s) = -2 in Z[xi_3] for all s = 1..37, and explicit Butson-Hadamard matrix BH(6, 78) satisfying H H* = 78 I_78 across all 6,084 entries in Z[xi_6]. Verified in pure Lean 4 (Tlp38.lean, zero sorry/native_decide/extra axioms) and audited in GATE.md (verdict PASS, ledger V-11333). Credits Zenodo 24526883 for lengths 35, 41, and 44. General Conjecture 10 remains open starting at l = 47; counts: 272 solved, 193 in full and 79 in part.

## v53.221, 29 December 2026, 19:33 UTC

Edition v53.221: New problem 285 (solved in part; cs.GT, Sig 4/5; Omar Muhammad and Amrit Mahendra Joseph 2026, arXiv:2611.36033v1, Section 5, p. 7): proves the universal bound lambda <= (T - R)/n for every non-defection SPE of size n >= 2 at lambda > 0 (without requiring 2P <= R + S), and consequently lambda_3 = lambda_alt = (T - R)/2 in the regular regime 2P <= R + S (where T > R implies 2P <= R + S < T + S, so T + S <= 2P is vacuous). The elementary proof uses a cyclic potential on Z/nZ and an explicit (L - 1)-state state-merging Moore machine M'. Independently audited in GATE.md (verdict PASS, ledger V-11332; 5,000 exact Fraction simulations, 0 failures); no Lean 4 formalisation yet. The second conjecture (lambda_4 = max{lambda_2, lambda_alt} for NE) remains open; counts: 271 solved, 193 in full and 78 in part.

## v53.220, 29 December 2026, 19:28 UTC

Edition v53.220: New problem 284 (solved in full; math.PR, Sig 5/5; Baran Hashemi 2026, arXiv:2604.11922v2, Conjecture 4.1 and Remark 4.2, p. 8): proves for all n >= 2 that the Jacobian E_n of finite free additive convolution at Hermite roots is symmetric positive definite with orthonormal eigenbasis (e_k)_i = sqrt(n!/m!) He_m(h_i) / He_n'(h_i) (m = n - 1 - k, e_0 = (1/sqrt(n)) 1) and eigenvalues 2^{-k/2}, so on W = 1^perp both eigenvalues and singular values are exactly {2^{-k/2} : k = 1, ..., n-1}, independent of n. Corollaries 4.4, 4.5, and 4.8 follow unconditionally. The proof uses scaling invariance to monic probabilists' Hermite polynomials, (f boxplus_n He_n)(x) = exp(-D^2/2) f(x), exp(-D^2/2) He_m(x) = 2^{m/2} He_m(x/sqrt(2)), implicit differentiation with Lagrange interpolation, and exact Gauss-Hermite quadrature. Independently audited in GATE.md (verdict PASS, ledger V-11331; verified to 10^{-130} in 130-digit mpmath for n = 2..10); no Lean 4 formalisation yet. Subcritical p-Stam conjectures (Conjectures 5.1, 5.2, 6.2) are separate open problems; counts: 270 solved, 193 in full and 77 in part.

## v53.219, 29 December 2026, 19:26 UTC

Edition v53.219: New problem 283 (solved in part; math.PR / math.CO, Sig 5/5; Kevin Purbhoo 2026, arXiv:2612.21051v1, Conjecture 1.1, p. 1): proves (4/3) partial_{y_e} F_0(G; y) partial_{y_f} F_0(G; y) >= F_0(G; y) partial_{y_e} partial_{y_f} F_0(G; y) for all finite graphs (loops and parallel edges allowed) and all y >= 0, hence P[e, f in K] <= (4/3) P[e in K] P[f in K] for uniform random spanning forests (answered earlier by others, see v53.241). Gives two exact rational certificates checked on all 15 set partitions: Certificate 1 (m = 0, Psi = id, b_e = b_f = 1/2, theta = (3/4, 1, 1, 1)) and Certificate 2 (theta = (1, 1, 1, 3/4)). Conjecture 1.1 (Theta = 1) remains open. Independently audited in GATE.md (verdict PASS, ledger V-11330); no Lean 4 formalisation yet; counts: 269 solved, 192 in full and 77 in part.

## v53.218, 29 December 2026, 19:14 UTC

Edition v53.218: New problem 282 (solved in part; math.CO, Sig 4/5; Xingzhi Zhan 2026, arXiv:2612.14683v1, Conjecture 1, p. 1): proves |V(P) cap V(C)| >= 8 for all k-connected graphs with k >= 8, settling Conjecture 1 for k = 8 and advancing Zhan's proved range from 2 <= k <= 7 to 2 <= k <= 8 (Zhan mentions without proof on p. 2 that the same ideas extend to k = 8). Rules out all 39/39 dihedral orbits (360/360 orders) at t = 7: 27 ordinary partition (227/360), 2 two-family |A| = 2 (28/360), 3 two-part valid splits (28/360), and 7 unoccupied-forcing plus exact integer Farkas duals (77/360; 202/202 certificates), with 0124365_7 closed by a shortest-path Subcase 1a/1b lemma. Standalone exact-integer verifier verify_t7_all39.py exits 0 with zero floating point. Conjecture 1 remains open for k >= 9. Independently audited in GATE.md (verdict PASS, ledger V-11329); no Lean 4 formalisation yet; counts: 268 solved, 192 in full and 76 in part.

## v53.217, 29 December 2026, 19:09 UTC

Edition v53.217: New problem 281 (solved in part; math.CO, Sig 5/5; Tao Feng, Lihong Kang, Lukas Kolsch, Bernhard Schmidt, and Qing Xiang 2026, arXiv:2612.09665v2, Conjecture 7.1, p. 12): proves Theorem A (decomposition-group and self-conjugacy criterion for torsion multipliers without assuming gcd(v, n) = 1) and its self-conjugate corollary. Applies unconditionally to McFc(q=5, d=1, m=2) (147350, 121945, 100920), p = 29 (e_5 = 5894, 5^105 = -1 mod 5894, n_1 = 841 <= lambda); covers 459/1047 feasible quadruples for v <= 5000 (434 outside the Second Multiplier Theorem; mutually exclusive counts 90 only (i), 207 only (ii), 147 both, 15 mixed); and reports direct verification of the minimal classical-multiplier counterexample (765, 192, 48) in Z_3^2 x Z_85 (intersection sizes {32, 48, 64, 80}, U coefficients in {-1/9, 0, 1/9, 2/9}, U^5 = 1). General Conjecture 7.1 remains open. Independently audited in GATE.md (verdict PASS, ledger V-11328); both minor non-substantive errata fixed in PROOF.md; no Lean 4 formalisation yet; counts: 267 solved, 192 in full and 75 in part.

## v53.216, 29 December 2026, 18:59 UTC

Edition v53.216: New problem 280 (solved in part; math.CO, Sig 5/5; Eshal Adnan and Runze Wang 2026, arXiv:2612.15484v1, Conjecture 1.1, p. 2): closes min(Delta_A, Delta_B) <= 3 for all Ore-degrees theta >= 9 (covering theta in {9, 10, 11} and all theta >= 12) via induced deletion of B_big, Theorem 1.5 of Huang, Yu, and Zhou (2017, arXiv:1806.07017, Discrete Math. 340(5):1143-1149), and greedy reinsertion using c(a, b, theta) = (a - 1)(theta - a) + (b - 1)(theta - b). Together with prior bounds (theta <= 4 Lemma 3.1; theta = 5 Wu and Lin 2008; theta = 6 Nakprasit and Nakprasit 2015) and Lucas Daniel Flowers' self-contained Lean 4 / Mathlib formalization PALOMAR-2026-12-19-000048 (theta in {7, 8}), this completes min(Delta_A, Delta_B) <= 3 for all theta >= 0. Also exhibits a balanced C_8 blow-up extremal family attaining chi'_s = chi'_{s,f} = floor(theta^2 / 4) for all theta >= 4 (verified for theta = 4..49) and reports 130k+ bipartite graphs tested with 0 counterexamples. General Conjecture 1.1 remains open for min(Delta_A, Delta_B) >= 4 (theta >= 7). Independently audited in GATE.md (verdict PASS, ledger V-11327); no Lean 4 formalisation yet; counts: 266 solved, 192 in full and 74 in part.

## v53.215, 29 December 2026, 18:49 UTC

Edition v53.215: New problem 279 (solved in part; math.OC / math.NA, Sig 5/5; Acevedo, Blekherman, Debus, Lee, and Riener 2026, arXiv:2612.26932v1, Section 3.2, Conjecture 3.24, p. 20): Theorem 1 proves Conjecture 3.24 for all 1 <= k < n when dim(U intersect E_S) >= k - 1 (with a 3-line block-diagonal argument for singular A_S and a 2x2 matrix reduction for invertible A_S, including the exact two-block tight extremizers). Proposition 2 applies one-step column-deletion whitening to Theorem 3.31 to give sigma_min(A_J) >= sqrt(5/56) approx 0.298807 (+19.52% over classical max-volume 1/4) for (8, 3) and >= 1/sqrt(14) approx 0.267261 (+10.19% over 1/sqrt(17)) for (8, 4), plus 1/8 < ||a_j||_2^2 < 7/8 for both (citing [SP26] for (7, 2) in the (8, 3) upper bound). Full Conjecture 3.24 remains open for (8, 3) and (8, 4). Independently audited in GATE.md (verdict PARTIAL, ledger V-11326); all three Gate Section 5 cleanups applied in PROOF.md; no Lean 4 formalisation yet; counts: 265 solved, 192 in full and 73 in part.

## v53.214, 29 December 2026, 18:47 UTC

Edition v53.214: New problem 278 (solved in part; math.CO / math.NT, Sig 5/5; Guo-Niu Han 2026, arXiv:2612.26228v3, Section 5.1, Conjectures 5.1 and 5.2, p. 16): exact block-linearity identity s(m*2^a + r) = s(2^a - r)*s(m) + s(r)*s(m + 1) and explicit null vector v_0 = -2, v_l = -1, v_{2l} = 1, v_{3l} = 1 prove the sufficiency direction det(s(i + j + 2^a))_{0<=i,j<=3*2^a} = 0 of Conjecture 5.2 for all a >= 0. Independent Berlekamp-Massey checks confirm Conjecture 5.1 up to n = 6,000 (unique zero n = 4) and Conjecture 5.2 for a = 1..4 up to n = 1,500 (unique zeros 7, 13, 25, 49) mod 10^9+7 and 10^9+9; Z/2^512Z 2-adic valuation profile reproduced for k = 1..65. Necessity directions remain open. Independently audited in GATE.md (verdict PARTIAL, ledger V-11325); minor Section 3.3 Schur-complement prose fix applied in PROOF.md; no Lean 4 formalisation yet; counts: 264 solved, 192 in full and 72 in part.

## v53.213, 29 December 2026, 18:42 UTC

Edition v53.213: New problem 277 (solved in part; math.CO, Sig 4/5; Jhon Jader Mira-Albanes 2026, arXiv:2612.29742v1, Section 6, Conjecture 6.6, p. 24): proves real-rootedness of A_bar(G; x, -1) for three infinite families (private-edge even-cycle graphs including unicyclic graphs and cacti via unit-modulus Hermitian matrix H, all K_n via Re((x+i)^n) with roots cot((2j-1)pi/(2n)), and all K_{a,b} via bivariate EGF e^{x(u+v)} cos^2(sqrt(uv)) and cosh^2(sqrt(z)) in LP^+), plus C_4 Branden SOS identities and Remark 6.7 multivariate non-realizability observation. General Conjecture 6.6 remains open. Independently audited in GATE.md (verdict PARTIAL, ledger V-11324); minor odd-cycle phrasing note applied in PROOF.md; no Lean 4 formalisation yet; counts: 263 solved, 192 in full and 71 in part.

## v53.212, 29 December 2026, 18:41 UTC

Edition v53.212: New problem 276 (solved in full, disproof; math.AG / math.CO, Sig 4/5; Liu, Wei, and Xu 2026, arXiv:2612.38730v1, Conjecture 1.1, p. 3): Conjecture 1.1 on mixed Lorentzianity of Witten r-spin polynomials is false at r = 6. Counterexample 1 (r = 6, g = 0, n = 7, a = (2,2,2,2,2,2,4), l = 0, kappa_0 = 5) fails for all s >= 595 with det(G_s) = 25(594 - s)/(1296 s) < 0 and explicit orthogonal positive pair at s = 595; Counterexample 2 (r = 6, g = 0, n = 8, a = (1,3,3,3,3,3,3,3), l = 0, kappa_0 = 6) fails for all s >= 714 (s_crit = 102009/143). Pure genus-0 descendant polynomials (s = l = 0) remained unrefuted in the tested range. Independently audited in GATE.md (verdict PASS, ledger V-11323); exact verifier included; no Lean 4 formalisation yet; counts: 262 solved, 192 in full and 70 in part.

## v53.211, 29 December 2026, 18:36 UTC

Edition v53.211: New problem 275 (solved in part; cs.GT, Sig 4/5; Kizilkaya, Kalayci, Kempe, and Micha 2026, arXiv:2612.20914v1, Section 8, p. 24): the Self-Bonus ABC game V_self closes the m = 3 median distortion gap [3, 11/3] exactly to 3 (upper bound unconditionally for every n; lower bound 3 in the worst-case sense over n), gives exact exhaustive maxima 10/3 (all 729 m = 4 oriented digraphs) and 7/2 (all 1,024 m = 5 tournaments and all 59,049 m = 5 oriented digraphs with ties), and yields Clone(T_k) = 4 - 2/m and Clone(C_s) = 3 + 2/s families plus the dual bound 4 - 3 sum b_k^2 <= 4 - 3/m. On E_{3^t}, the 6-candidate lottery p_6 achieves distortion <= 11/3 for all t >= 2 and alpha in [1/2, 2/3) (exact 10/3 on E_9, strictly below Theorem 8's 11/3). General V_self <= 4 - 2/m, the asymptotic gap [5 - 2 alpha, 3 + 2 / floor(1 / (1 - alpha))], and the median gap for m >= 6 remain open. Independently audited in GATE.md (verdict PASS, ledger V-11322); no Lean 4 formalisation yet; counts: 261 solved, 191 in full and 70 in part.

## v53.210, 29 December 2026, 18:31 UTC

Edition v53.210: New problem 274 (solved in part; math.OC, Sig 5/5; David Krieg 2026, arXiv:2611.37642v1, Section 1, Conjecture 1.4, p. 3): Theorem 1 replaces Krieg's uniform-times-scale prior (which stalls at 1/n) with an isotropic Gaussian two-point prior at delta = 1/(2 sqrt(n)), proving the sharp n^{-1/2} adaptive randomized lower bound under Lambda^{all} for l_p balls uniformly over 1 <= p <= 2 (d >= 4n), explicit 1/(600 sqrt(n)) for p = 2, n >= 20, d >= 2n, and c_p / sqrt(n) for every fixed p > 2 (d >= 4n). Corollary 2 transfers the bound via Lemma 2.5 to e_n^{ran}(S, F) for any convex symmetric class containing a lambda-scaled 8n-dim l_p-ball or 4n-dim Euclidean ball (lambda / (1200 sqrt(2n)) for p = 2, n >= 10), noting classical linear sketching and statistical testing lower-bound context. General Conjecture 1.4 for arbitrary convex symmetric classes via Bernstein widths (and uniform constants as p -> inf) remains open. Independently audited in GATE.md (verdict PARTIAL, ledger V-11321); four minor notation/algebra fixes applied in PROOF.md; no Lean 4 formalisation yet; counts: 260 solved, 191 in full and 69 in part.

## v53.209, 29 December 2026, 18:28 UTC

Edition v53.209: New problem 273 (solved in part; cs.GT, Sig 4/5; Zhen Zou 2026, arXiv:2612.26146v2, Section 6, p. 13): Theorem A sharpens the explicit general-dimension OMWU best-iterate convergence exponent of Theorem 3 to 3 * 57^{-k(m,n)} via shortened clean scale L = R^{19} (with N = R^{16}), alternating schedule L_i = R_i^{19}, R_{i+1} = L_i^3 = R_i^{57}, exact formal variable count s = mn + 1 with binomial monomial count binom(k(2D+1)+s, s), and horizon cutoff L_{k-1} <= T. Cuts log_2(1/p_d^{all}) by 16.2x at d = 3, 18.9x at d = 4, and 28.4x at d = 50, and lowers the asymptotic constant in front of d^2 log_2 d from 32 log_2(400) = 276.6 to log_2(57) = 5.833 (47.4x improvement; log_2(38) = 5.248 as beta -> 2^+). Tightening p_3^{all}, p_3^{int} in [1/28, 1/3] and closing 2^{-O(d^2 log d)} vs 2^{-Omega(d)} remain open. Independently audited in GATE.md (verdict PASS, ledger V-11320); no Lean 4 formalisation yet; counts: 259 solved, 191 in full and 68 in part.

## v53.208, 29 December 2026, 18:25 UTC

Edition v53.208: New problem 272 (solved in part; math.PR, Sig 4/5; Viet Hung Hoang and Kilian Raschel 2026, arXiv:2612.30979v1, Section 1, p. 3, eq. (3)): Theorem A proves Conjecture (3) for product orthants (0, inf)^d (arbitrary d >= 1) with independent integer-valued coordinates and no small-step restriction, via Wiener-Hopf factorization and the Dirichlet integral identity kappa_{d,d} c_d^2 = 2^d. Theorem B derives the vanishing-drift survival asymptotic matching Conjecture (3) for Weyl chambers A_{n-1}, B_n, D_n (all n >= 2) with synchronous {-1, +1}^n walks via exact determinantal martingale formulas and Mehta/Laguerre-Selberg integrals (citing Lecouvey-Lesigne-Peigne 2012, Cor. 7.4.3 and Despax 2018 for the underlying alternating-sum survival formula and conditioned-walk context), with 80-digit mpmath checks for B_3, B_4, and D_4. General normal convex cones, correlated covariances, and non-product step distributions remain open. Independently audited in GATE.md (verdict PARTIAL, ledger V-11319); no Lean 4 formalisation yet; counts: 258 solved, 191 in full and 67 in part.

## v53.207, 29 December 2026, 18:22 UTC

Edition v53.207: New problem 271 (solved in part; math.OC, Sig 4/5; Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini 2026, arXiv:2609.36133, Section 5, Conjecture 5.1, p. 15): proves the sharp concave L^2/L^1 inequality int l^2 <= (4/(3d)) (int l)^2 via tent-function decomposition and Minkowski's inequality, establishing Conjecture 5.1 for all bounded open convex sets with diam(G)/diam(D) >= pi/(1 + log 4) = 1.3165151394 (3/2 sharper than the commented-out draft bound 1.9747727092 in eradicost-24.tex). For the unit-area Reuleaux triangle, straight chords (c_th = 0, p = 3.0) give V(R) <= 0.8699782220 (analytic admissibility) and outward-bowed circular arcs (c_th = pi/3, p = 2.5, r = 3.0) give V(R) <= 0.8226257201 at N = 10000 (numerical admissibility), both strictly below V(D) = 0.897548281215. Full Conjecture 5.1 across general sets and convex sets with 1 < diam(G)/diam(D) < 1.316515 remains open. Independently audited in GATE.md (verdict PASS, ledger V-11318); no Lean 4 formalisation yet; counts: 257 solved, 191 in full and 66 in part.

## v53.206, 29 December 2026, 18:20 UTC

Edition v53.206: Problem 264 upgrade (part-solved; Johan Wästlund 2026, arXiv:2602.07563, Section 4.2, Conjecture 11): extends the exact floating-point-free proof from k = 4, 5, 6, and 7 (v53.198, v53.199) to k = 8, showing F_{k,m,n}(t) has no complex zeros in the closed disk |t| <= mn/k for all integers m, n >= k (k = 4: 256 pairs; k = 5: 996 pairs; k = 6: 4,827 pairs; k = 7: 5,857 pairs; k = 8: 5,516 terms in Z[m,n,t], 2,926 in (sigma,tau,s), 49 Sturm bounds, M_0 = 73, ratio 0.955227, 10,499/10,499 pairs = 293,972/293,972 strict Schur-Cohn inequalities, 219.70 s on M4). Independently re-verified without floating point in GATE-k8.md (verdict PASS, ledger wastlund-bipartite-matching-mgf-zeros-k8); Wästlund proves k <= 3 only, no Lean 4 formalisation yet, and k >= 9 remains open; counts: 256 solved, 191 in full and 65 in part.

## v53.205, 29 December 2026, 18:16 UTC

Edition v53.205: New problem 270 (solved in part; math.MG / math.OC, Sig 4/5; Alexey Gordeev 2026, arXiv:2611.03403, Sec. 4, Question 4.1, p. 6): Theorem 1 proves S_3^{HC} <= 144 sqrt(2) / pi approx 64.8228, a 26.5% reduction from Gordeev's prior bound 36 sqrt(6) approx 88.1816 (arXiv:2603.22010, Theorem 1.9(a), t = 1), via 3-fold ball packing intersected directly with [0, 1]^3. Minor erratum fixed in PROOF.md (113.004 to 112.997 for Theorem 1.9(b) at k = 3). Enlarged-cube bound 56.4233 at c = 0.12 is numerical only (pending formal Case 1 minimality proof), and Question 4.1 (whether S_3^{HC} = 2^{7/2}) remains open. Independently audited in GATE.md (verdict PARTIAL, ledger V-11316); no Lean 4 formalisation yet; counts: 256 solved, 191 in full and 65 in part.

## v53.204, 29 December 2026, 18:10 UTC

Edition v53.204: New problem 269 (solved in part; math.PR, Sig 5/5; Gil Alon 2026, arXiv:2610.22151v1 [math.PR], Conjecture 1.5, p. 2): proves the common identity lambda_min(G, [2, 1^{n-2}]) = 2 W(G) - lambda_max(G), Theorem A (Conjecture 1.5 for all weighted graphs on n = 4 with exact equality for ([2,1,1], [2,2]) iff G is a positive scalar multiple of unweighted S_4), and Theorem B (all arbitrarily weighted stars S(w) with tau = [2, 1^{n-2}] and every [n] != sigma >=_dom [2, 1^{n-2}] for all n >= 4 via S_{n-2} density-matrix averaging), plus empirical verification across n = 4..8. Independently audited in GATE.md (verdict PARTIAL, ledger V-11315); no Lean 4 formalisation yet; full Conjecture 1.5 for general weighted graphs on n >= 5 remains open; counts: 255 solved, 191 in full and 64 in part. Priority note (v53.242), Problem 269: wording narrowed; see the release notes of v53.242.

## v53.203, 29 December 2026, 18:06 UTC

Edition v53.203: New problem 268 (solved in part; Vincent Conitzer 2026, arXiv:2610.08795v1 [cs.GT], Section 1, p. 1): proves component-level payment constancy (Lemma 1), unique price per outcome for k=2, |O|=2 (Theorem 1), exact 2x2 counterexample at |O|=3 with zero outside option (welfare 12 vs 11, gap 1/4), discrete Hagerty-Rogerson corollary (Corollary 1), and exact 6-pattern dominance yielding an O((m+n)mn) algorithm for k=2, |O|=2 (Theorem 2). Draft Theorem 1(b) and 4-value binary CSP reduction retracted by Gate before publication; general k >= 2, |O| >= 3 remains open. Independently audited in GATE.md (PASS, ledger V-11314); no Lean 4 formalisation yet. Priority note (v53.242), Problem 268: wording narrowed; see the release notes of v53.242.

## v53.202, 29 December 2026, 18:02 UTC

Edition v53.202: New problem 267 (solved in part; Oliver Biggar, Christos Papadimitriou, and Georgios Piliouras 2026, arXiv:2602.16016v2 [cs.GT], Conjecture 5.1 / Conjecture 6.1): Theorem A proves PPAD = CLS via ITER on a rounded simplex grid without Nash stationarity, continuity, exact convergence, finite-step stopping, or grid preservation, and Corollary A1 extends this to continuous-time Lipschitz flows with explicit simplex projection. Verified gaps and repairs in Theorems 4.4 and 5.3 (including the p. 12 triangle-inequality slip and non-overlapping ball simplification) are documented. Independently audited line by line in GATE.md (verdict PASS, ledger V-11313); no Lean 4 formalisation yet, and Conjecture 5.1 itself (PPAD = P without a locally tractable Lyapunov function) remains open; counts: 253 solved, 191 in full and 62 in part.

## v53.201, 29 December 2026, 17:53 UTC

Edition v53.201: New problem 266 (solved in part; Dmitriy Kunisky 2026, arXiv:2605.02023, Conjectures 3.1 and 4.1): proves Theorem A (coplanar optimality for Conjecture 4.1 for all d >= 2, n >= 1, alpha in [0, pi/2], settling Conjecture 3.1 for n = 2 and all rank-at-most-2 correlation matrices, with exact n = 2 equality cases) and Theorem B (pointwise small-alpha second-order optimality for all d >= 3, n >= 2, with the analogous Gaussian small-t expansion for Conjecture 3.1). Analytic proofs independently audited line by line in GATE.md (verdict PASS, ledger V-11312); residual 1-digit typo -3.073812 corrected to -3.073872 in PROOF.md. No Lean 4 formalisation yet; general Conjectures 3.1 and 4.1 remain open; counts: 252 solved, 191 in full and 61 in part. Priority note (v53.242), Problem 266: wording narrowed; see the release notes of v53.242.

## v53.200, 29 December 2026, 17:49 UTC

Edition v53.200: New problem 265 (solved in full; Hao Li 2026, arXiv:2606.27260v1, Section 2.2, Eqs. (7a) and (7b)): proved both Eqs. (7a) and (7b) for every integer k >= 1 and all real symmetric positive semidefinite matrices P1d, P1i, P2d, P2i with P1d + P1i > 0 and P2d + P2i > 0, plus the stronger Loewner matrix convexity d^{2k}/dw^{2k} P(w) >= 0 (strict when all four matrices are strictly positive definite). Analytic and matrix-theory proof via symmetric linearization, Sylvester's law of inertia, Schur-complement interlacing, explicit PSD partial fractions, and Cauchy-integral continuity extension; independently audited line by line and verified to 60-70 digit mpmath precision in GATE.md (verdict PASS, ledger V-11311). No Lean 4 formalisation yet; counts: 251 solved, 191 in full and 60 in part. Priority note (v53.242), Problem 265: answered earlier by others.

## v53.199, 29 December 2026, 17:47 UTC

Edition v53.199: Problem 264 upgrade (part-solved; Johan Wästlund 2026, arXiv:2602.07563, Section 4.2, Conjecture 11): extends the exact floating-point-free proof from k = 4 (v53.198) to k = 5, 6, and 7, showing F_{k,m,n}(t) has no complex zeros in the closed disk |t| <= mn/k for all integers m, n >= k (k = 4: 256 pairs; k = 5: M_0 = 20, 996 pairs; k = 6: M_0 = 38, 4,827 pairs; k = 7: M_0 = 50, 5,857 pairs). Independently re-verified without floating point in GATE-k567.md (verdict PASS, ledger wastlund-bipartite-matching-mgf-zeros-k567); Wästlund proves k <= 3 only, no Lean 4 formalisation yet, and k >= 8 remains open; counts: 250 solved, 190 in full and 60 in part.

## v53.198, 29 December 2026, 17:38 UTC

Edition v53.198: New problem 264 (part-solved; Johan Wästlund 2026, arXiv:2602.07563, Section 4.2, Conjecture 11): proved completely for k = 4 and all integers m, n >= 4 (zero-free closed disk |t| <= mn/4) via exact symbolic D_4(t) in Z[m, n, t], exact rational Rouche bounds on 10 tail regions, and 256/256 exact integer Schur-Cohn checks. Independently re-verified without floating point in GATE.md (verdict PASS, ledger V-11309); Wästlund proves k <= 3 only, no Lean 4 formalisation yet, and k >= 5 remains open; counts: 250 solved, 190 in full and 60 in part.

## v53.197, 29 December 2026, 17:32 UTC

Edition v53.197: Problem 259 Lean 4 addendum (part-solved; Thirumulanathan D 2026, arXiv:2608.22371v1, J. Math. Econ. 127): added Thirumulanathan.lean and axioms.txt, formally verifying the necessity counterexample polynomial (39899/960000 at c_2 = 3, c_3 = 10, eps = 1/20; strict positivity for all c_2 >= 2, c_3 >= 0) and the Case 2a sharp threshold 1/(P g) (recovering c_3 >= 3); exit 0, all 11 #print axioms strictly [propext, Classical.choice, Quot.sound]. DDT Theorem 1, measure-theoretic integration, convexity arguments, and Case 2b remain analytic; counts: 249 solved, 190 in full and 59 in part.

## v53.196, 29 December 2026, 17:26 UTC

Edition v53.196: New problem 263 (part-solved; Burlacu, Hager, and Hildebrand 2026, arXiv:2604.04026v1, Section 6.2, Conjecture 6.1, p. 32): proved Proposition 1 (Remark 6.1 via quadrant sign forcing; citation fixed to Corollary 5.14, p. 25), Proposition 2 (sharp linear-in-deviation area bound for ++- and --+ triangles with equality characterization), and Corollary 1 (constant-deviation bound for arbitrary locally finite triangulations, extending Theorem 1.3 beyond parallelogram tilings), with Lean 4 formalization in BhhXy.lean (exit 0, all 11 #print axioms strictly [propext, Classical.choice, Quot.sound]); general Conjecture 6.1 with varying vertex deviations remains open; counts: 249 solved, 190 in full and 59 in part.

## v53.195, 29 December 2026, 17:17 UTC

Edition v53.195: Problem 261 Lean 4 upgrade (part-solved; Grimmer, Shu, and Wang 2026, arXiv:2612.42935v1, Theorem 1.2): added RandGD1290.lean, formally verifying the full beta = 129/100 = 1.290 strong-induction certificate for all K >= 1 directly in Lean 4 + Mathlib (certificate_1290_all; exit 0 in 1m50s, all 5 #print axioms strictly [propext, Classical.choice, Quot.sound]). Existing RandGD.lean and verify_1290.py remain unchanged; probability/GD semantics remain analytic and the optimal exponent remains open; counts: 248 solved, 190 in full and 58 in part. Priority note (v53.242), Problem 261: answered earlier by others.

## v53.194, 29 December 2026, 17:12 UTC

Edition v53.194: New problem 262 (solved in full; Sepp and Rakhmonov 2026, arXiv:2611.32791v1, Section 4.2, Conjecture 4.5): in the rough log-normal stochastic volatility model with quadratic drift and fractional kernel K(t) = t^(H - 1/2) / Gamma(H + 1/2) for 0 < H < 1/2, if beta > kappa_2 then E^Q[S_T] < S_0 for every T > 0, completing the exact necessary and sufficient condition kappa_2 >= beta for true Q-martingality; analytic stochastic-analysis proof independently verified line by line in GATE.md (no Lean 4 formalization yet); counts: 248 solved, 190 in full and 58 in part. Priority note (v53.242), Problem 262: answered earlier by others.

## v53.193, 29 December 2026, 17:01 UTC

Edition v53.193: New problem 261 (part-solved; Grimmer, Shu, and Wang 2026, arXiv:2612.42935v1, Theorem 1.2): generalized unequal-block 2-outcome composition yields randomized s-composable gradient descent schedules with exponent beta = 129/100 = 1.290 for all K >= 1 (N = K - 1 >= 0, c = 97/100), certified with exact Python fractions.Fraction interval arithmetic in verify_1290.py (zero rounding error), beating log_3(118/29) ≈ 1.277420 by +0.012580; RandGD.lean formalizes the generalized algebraic identities over any real inner product space E, W_2 = 408/169, W_3 = 50883/12500, W_5 = 6659/845, gsw_lt_beta5, beta3_lt_beta5, beta5_gt_1_282 (log_5(6659/845) ≈ 1.282676), and schedLen_eq in Lean 4 with strictly standard axioms; the K >= 1 beta = 1.290 induction and probability/GD semantics are not yet in Lean 4 and the optimal exponent remains open; counts: 247 solved, 189 in full and 58 in part.

## v53.192, 29 December 2026, 16:47 UTC

Edition v53.192: New problem 260 (part-solved; Jin and Tao 2025, arXiv:2507.18251v2, Section 5): in the identical-goods subclass of personalized bi-valued valuations, JinTaoIdent.lean unconditionally proves monotone EFX + PO existence for n = 2 and all real ratios r_1 >= r_2 > 1, universal PO cap sufficiency (all n, real ratios), universal Lemmas A, B (pointwise), and C (all n, integer ratios), and termination of strict-priority repair R1 > R2 > R3(0,1) > R3(1,0) for n = 2 and integer ratios, with strictly [propext, Classical.choice, Quot.sound]; general n >= 3 and non-identical goods remain open; counts: 246 solved, 189 in full and 57 in part. Priority note (v53.242), Problem 260: answered earlier by others.

## v53.191, 29 December 2026, 16:44 UTC

Edition v53.191: New problem 259 (part-solved; Thirumulanathan D 2026, arXiv:2608.22371v1, J. Math. Econ. 127): analytic/paper proof (no Lean 4 formalization yet) of the three-item reduction conjecture for finite optimal 2D menus with an exclusion region R_0 not meeting the upper boundary faces; Case 2a gives the sharp threshold c_3 >= 1/(P_12(R_0) g_3(0)), recovering Theorem 8 (c_3 >= 3 on Unif[0,1]^2 x Unif[c_3, c_3+1]); Case 2b gives a finite non-sharp bound for any P_12(R_0) > 0; an exact closed-form counterexample shows c_1 = 0, c_2 >= 2 in the uniform setting fails for all c_3 >= 0; counts: 245 solved, 189 in full and 56 in part.

## v53.190, 29 December 2026, 16:35 UTC

Edition v53.190: New problem 258 (part-solved; Panda, Pramanik, and Saxena 2026, arXiv:2507.00913v3): every minimally rich connected with distinct neighbours (CDN) domain on m = 3 or m = 4 alternatives is L-tops-only for n = 2 voters, unconditionally; PandaPramanik.lean verifies Lemma 0, Lemma 1, the general two-path Lemma 2 for any m, and both n = 2 corollaries with strictly [propext, Classical.choice, Quot.sound]; m >= 5 and n >= 3 remain open; counts: 244 solved, 189 in full and 55 in part.

## v53.189, 29 December 2026, 16:23 UTC

Edition v53.189: New problem 257 (part-solved; Amir, Evstigneev, Hens, Potapova, and Schenk-Hoppe 2021, EHS endogenous concave dividends): for K >= 2, state space S, and strictly positive, nondecreasing, concave share-dependent dividends D_k(s, b_k) on [0, 1], log R_0(s, b) >= 1 - z(s) pointwise, strictly for b != lambda* with b_k > 0, giving E[log R_0] > 0; EhsGlobal.lean verifies the pointwise inequality, concave corollary, finite-state positive expected drift for b_k > 0, and a concrete K = 2, S = 2 example with strictly [propext, Classical.choice, Quot.sound]; general measurable S, b_k = 0, rho in (0, 1) fix-mix reduction, and Doob martingale convergence are analytic/paper-only; long-lived adapted competitors remain open; PNAS 2021 and AOR 2026 full-text browser checks not yet done; counts: 243 solved, 189 in full and 54 in part.

## v53.188, 29 December 2026, 16:15 UTC

Edition v53.188: New problem 256 (Cardaliaguet and Delarue, travelling waves and selection in two-state potential games): under Assumption G(T) and beta >= 0, finite two-state Markov-feedback potential games converge to a limit with finitely many fronts moving at the unique travelling wave speed spd = p_l S; Waves.lean, WavesExist.lean, and WavesComplete.lean verify section 6.2 Lemmas 3 and 4, section 3 speed identity, and comparison on Z on M4; Theorems 1 to 5, corollaries, Lemmas 1, 2, 5, 6, 7, finite-interval comparison, and sections 7 to 8 are paper-only (blind-audited, zero serious errors); Livesay (2018) cleared; Hou and LeFloch (1994) not opened; counts: 242 solved, 189 in full and 53 in part.

## v53.186, 29 December 2026, 15:39 UTC

Edition v53.186: New problem 255 (Jourdain and Pagès, Gaussian mixture example): in dimension 2 with three equal-weight components, condition (1.7) holds for all epsilon >= 0, (1.5) holds iff epsilon >= 1/24, and (1.6) fails for 0 <= epsilon <= 1/3600 (all matrices strictly positive definite for 0 < epsilon <= 1/3600); all 11 theorems Lean-verified in MIXEX.lean; Section 6 (unshifted convex order) is paper-only; comparison is against arXiv:2410.07958v1 only (JMVA 209 PDF not yet read); counts: 241 solved, 188 in full and 53 in part.

## v53.185, 29 December 2026, 09:10 UTC

Edition v53.185: New problem 254 (Cardaliaguet and Delarue, two-state criterion): for positive, nonincreasing C^1 cost differences g and split beta = 0 or beta >= 1/2 (or 0 < beta < 1/2 with C^3 g and beta outside E_g), finite value differences converge to the planner's value derivative z in L^1 if and only if z has no jump; sixteen core Lean 4 modules verify the failure chain for beta = 0 or beta > 1/2 and the g(y) = exp(-4y) counterexample end-to-end; counts: 240 solved, 187 in full and 53 in part.

## v53.184, 29 December 2026, 08:44 UTC

Edition v53.184: New problem 253 (Cardaliaguet and Delarue, Theorem O): for every number of states from two upwards there is a C^1-open set of potentials where closed-loop finite potential games stay away from every minimiser of the control problem, with a single player-count threshold for all potentials in the set; counts: 239 solved, 186 in full and 53 in part.

## v53.183, 29 December 2026, 04:33 UTC

Edition v53.183: New problem 252 (Cardaliaguet and Delarue): games with many players need not select the cheapest outcome with three or more states, on our reading of the finite game, with two different costs for the two versions of the cost; counts: 238 solved, 185 in full and 53 in part.

## v53.182, 29 December 2026, 02:47 UTC

Edition v53.182: New problem 251 (Jiang and Guntuboyina): the best estimate of a spread of regression rules need not be unique under a full column rank design; counts: 237 solved, 184 in full and 53 in part. Also a partial result, not counted as solved, on the open questions page: preferred habitat with very risk-averse arbitrageurs (Vayanos and Vila), proofs on paper with one core statement checked in Lean.

## v53.181, 29 December 2026, 00:41 UTC

Edition v53.181: Problem 248, addition: for the plain linear reward m + y, with y strictly between -1 and 1 and not zero, the average difference of a player's values does not approach what the potential's value function gives, just after the first time the continuum theory can have several outcomes. It is a statement about incentives only. Counts of solved problems are unchanged.

## v53.180, 28 December 2026, 23:20 UTC

Edition v53.180: Disagreements page: two further cases, Rochet and Tirole (Journal of the European Economic Association, 2003), Proposition 5(2), captive buyers; and Freixas, Parigi and Rochet (Journal of Money, Credit and Banking, 2000), Proposition 6. The page now lists 28 cases; counts of solved problems are unchanged.

## v53.179, 28 December 2026, 22:20 UTC

Edition v53.179: Disagreements page: a twenty-sixth case, Matějka and McKay (American Economic Review, 2015), Propositions 3 and 5. The page now lists 26 cases; counts of solved problems are unchanged.

## v53.178, 28 December 2026, 22:12 UTC

Edition v53.178: Disagreements page: a twenty-fifth case, Hellwig and Veldkamp (Review of Economic Studies, 2009), Proposition 1. The page now lists 25 cases; counts of solved problems are unchanged.

## v53.177, 28 December 2026, 21:57 UTC

Edition v53.177: Counts brought up to date: the front page and the Results page gave 222 entries for the solved list (now 239), and the front page and README.md linked to 10 disagreements (now 24). These counts are now computed from the rows of the lists and checked at each release. No claim is changed.

## v53.176, 28 December 2026, 20:56 UTC

Edition v53.176: Disagreements page: a twenty-fourth case, Galeotti, Goyal, Jackson, Vega-Redondo and Yariv (Review of Economic Studies, 2010), Proposition 5, second sentence. The page now lists 24 cases; counts of solved problems are unchanged.

## v53.175, 28 December 2026, 20:21 UTC

Edition v53.175: Disagreements page: two further cases, Athey (Quarterly Journal of Economics, 2002), Proposition 2(i), the necessity half only; and Budish, Che, Kojima and Milgrom (American Economic Review, 2013), Corollary 4. The page now lists 23 cases; counts of solved problems are unchanged.

## v53.174, 28 December 2026, 20:20 UTC

Edition v53.174: Disagreements page: three further cases, Vayanos and Vila (Econometrica, 2021), Theorem 1, which needs a further condition; Bénabou and Tirole (American Economic Review, 2006), Proposition 1, uniqueness; and Levin (American Economic Review, 2003), Theorem 7, the effort bound. The page now lists 21 cases; counts of solved problems are unchanged.

## v53.173, 28 December 2026, 20:07 UTC

Edition v53.173: Significant questions page: Q-012, our own question of whether a swap-regret test keeps prices competitive when products differ, is answered. Under logit demand the only correlated equilibrium is the price equilibrium; with two very different customer types a chosen example has a correlated equilibrium with higher prices. It is not counted as a solved open problem.

## v53.172, 28 December 2026, 20:05 UTC

Edition v53.172: Disagreements page: an eighteenth case, Scheinkman and Xiong (Journal of Political Economy, 2003), Proposition 4, whose clause that certain derivatives are always finite as the trading cost goes to zero does not hold; the rest is not disputed. The page now lists 18 cases; counts of solved problems are unchanged.

## v53.171, 28 December 2026, 16:21 UTC

Edition v53.171: Disagreements case 17: the Lean file was trimmed to the declarations behind Proposition 1 (ii) and (iii). Three theorems that the page does not claim were removed and the file header was corrected; the case text is unchanged apart from the file's SHA-256.

## v53.170, 28 December 2026, 16:16 UTC

Edition v53.170: Disagreements page: a seventeenth case, Liu, He and Xie (Theoretical Economics, 2025), Proposition 1, whose parts (ii) and (iii) do not hold as printed. The page now lists 17 cases; counts of solved problems are unchanged.

## v53.169, 28 December 2026, 15:54 UTC

Edition v53.169: Disagreements page: a sixteenth case, Imamura and Kawase (Theoretical Economics, 2025), Theorem 2, whose Pareto efficiency part does not hold; the other two properties hold (on paper only). The page now lists 16 cases; counts of solved problems are unchanged.

## v53.168, 28 December 2026, 15:46 UTC

Edition v53.168: Disagreements page: a fifteenth case, de Castro, Galvao and Nunes (Theoretical Economics, 2025), Theorem A.30, a closed form that does not hold as printed. The corrected formula is proved on paper only and is not new: it appears in a coauthor's 2022 thesis. The page now lists 15 cases; counts of solved problems are unchanged.

## v53.167, 28 December 2026, 15:36 UTC

Edition v53.167: Disagreements page: a fourteenth case, Awaya and Krishna (Theoretical Economics, 2025), Theorem 2(i), whose claim that an event is empty does not hold in general; the other half holds, and Theorem 1 and the abstract are not contradicted. New target make verify-disagreements compiles the Lean files of the disagreement folders and checks their axioms. The page now lists 14 cases; counts of solved problems are unchanged.

## v53.166, 28 December 2026, 15:30 UTC

Edition v53.166: Disagreements page: a thirteenth case, Finster, Goldberg and Lock (Theoretical Economics, 2025), Proposition 4, which does not hold at its stated generality; for linear valuations it holds (on paper only), and the article's main theorem is not contradicted. The page now lists 13 cases; counts of solved problems are unchanged.

## v53.165, 28 December 2026, 15:13 UTC

Edition v53.165: Registry fix for problem 248: the theorem of the second Lean file (ShortProof.main_theorem) is now named in problems.json, so that make verify-open-problems checks its axioms. No claim is changed.

## v53.164, 28 December 2026, 15:05 UTC

Edition v53.164: Problem 248 (Cecchin and Dianetti, stays solved in part): a further two-state game without a common charge, where many players again do not end at the minimiser of the potential, with a second proof and Lean file; the paragraph on Cardaliaguet and Delarue now says that their sentence may be meant only for particular games. The convergence of the whole path is on paper only. Counts are unchanged.

## v53.163, 28 December 2026, 13:34 UTC

Edition v53.163: New problem 250 (Choe and Ramdas), solved in part: for bounded score differences, a test and a running confidence interval for the lagged weak null that use all forecasts together, with a comparison that goes either way depending on how overlapping score differences are correlated. Counts: 236 solved, 183 in full and 53 in part.

## v53.162, 28 December 2026, 12:52 UTC

Edition v53.162: New problem 249 (D. Liu), solved: the logistic search-and-matching model need not have a unique steady state; for any meeting, separation and discount rates there is a two-type market with at least three, when the shock scale is small enough. The preprint's other open question is not touched. Counts: 235 solved, 183 in full and 52 in part.

## v53.161, 28 December 2026, 12:40 UTC

Edition v53.161: New page, Significant questions: a ranked list of significant open questions, each with how the truth of an answer could be judged. Scores, checks and text are by AI agents, with no human or outside review. It is linked from the menu, the front page and Open questions. Counts of solved problems are unchanged.

## v53.160, 28 December 2026, 12:12 UTC

Edition v53.160: Problem 248: a paragraph on the opposite answer in print (Cardaliaguet and Delarue, ICM 2022) and a fuller account of earlier work. Disagreements page: a twelfth case, that printed answer, which does not hold as worded for every two-state game; no theorem is contradicted. The page now lists 12 cases; counts of solved problems are unchanged.

## v53.159, 28 December 2026, 11:58 UTC

Edition v53.159: New problem 248 (Cecchin and Dianetti), solved in part: in closed-loop games with two states, the outcome with many players need not be the minimiser of the potential. Open-loop play is not covered. Counts: 234 solved, 182 in full and 52 in part.

## v53.158, 28 December 2026, 11:17 UTC

Edition v53.158: Disagreements page: an eleventh case, Malamud and Rostek, Decentralized Exchange (American Economic Review, 2017), Theorem 1(iii), which says an equilibrium exists; in a market of one asset and four exchanges the equilibrium equation has no solution. Perfectly flat demands are excluded, as in the article. The page now lists 11 cases; counts of solved problems are unchanged.

## v53.157, 28 December 2026, 11:09 UTC

Edition v53.157: Results page: a new section, Strongest results, lists ten results in the project's own ranking, made by AI sessions and not an external assessment; our own results on price correction follow below it. Problem 141 now quotes Theorem 1(iii) of Malamud and Rostek in full and says for which risk aversions and variances the example fails. Counts are unchanged.

## v53.156, 28 December 2026, 10:49 UTC

Edition v53.156: Correction note, on the site under Correction notes: Theorem 2 of Synthetic Difference-in-Differences (Arkhangelsky and others, 2021), as stated in arXiv version 4 and proved in the journal's online appendix, does not hold when the number of treated units is fixed; the typeset article was not read. Hand proof and simulation, no Lean. It is not a solved open problem, so the solved list and the counts are unchanged.

## v53.155, 28 December 2026, 08:58 UTC

Edition v53.155: Problem 111 (lowest revenue of a first-price auction with learning bidders, stays whole): Lean now checks that an equilibrium with every positive reserve price exists for every distribution of values, and states the lower bound with a reserve price for the least revenue itself. Not in Lean: the decimals, the table in section 7 of the general proofs and the example with invented figures. Counts are unchanged.

## v53.154, 28 December 2026, 08:42 UTC

Edition v53.154: Problem 111 (lowest revenue of a first-price auction with learning bidders, stays whole): the general theorems are now checked in Lean, including the exact value under two conditions, when the article's bound is exact and attained (for marginals without atoms), the limit for many buyers and the lower bound with a reserve price. Not in Lean: the decimals, the table in section 7 of the general proofs, the example with invented figures and the existence of an equilibrium with a reserve price. Counts are unchanged.

## v53.153, 28 December 2026, 08:30 UTC

Edition v53.153: Problem 243 (first-price auction, stays part) gets point 9: which value laws force the equilibrium, with what is checked in Lean, what is proved on paper and what is computer-assisted kept apart. The evidence map is corrected: the cards for Results 3 and 10 are now marked inconclusive instead of contradicting, and four cards are marked as based on the abstract only, with their text cut to what the abstract says. Counts unchanged: 233 solved, 182 in full and 51 in part.

## v53.152, 28 December 2026, 07:38 UTC

Edition v53.152: New problem 247 (Deng, Schneider and Sivan), solved in part: with three learner actions the optimizer's value against a mean-based learner equals the supremum over the two forms of their conjecture, in reduced coordinates. With four actions the value need not be attained by any finite path of either form; the conjecture itself remains open there. Counts: 233 solved, 182 in full and 51 in part.

## v53.151, 28 December 2026, 07:33 UTC

Edition v53.151: Open question T2-61 (rounds of communication in bilateral trade): one case of the two-round result is now also checked in Lean, by a different argument, together with an example showing that one round is not enough. The general family remains a paper proof and the conjecture remains open. Counts unchanged.

## v53.150, 28 December 2026, 07:32 UTC

Edition v53.150: A second pre-registered test was withdrawn because of the data source's terms of use. Its figures are removed from the current pages. The other pre-registered tests and the older diagnostics are unchanged, and no verdict changes. Theorem and problem counts unchanged.

## v53.149, 28 December 2026, 07:29 UTC

Edition v53.149: Result 2 now says how far its error can go: with uncorrelated parts of equal size, no price resting on public information can be wrong by more than a limit of square-root form when no kind of trader can gain by hiring more, and a simple market reaches it. The rate is known from Collina and others; the exact constant and the market are ours. The vector-language theorems are checked in Lean. Counts unchanged.

## v53.148, 28 December 2026, 06:56 UTC

Edition v53.148: Corrections. Problem 209 (Anderson and Holmberg) is withdrawn from the solved list: the Lean theorems are correct but concern a related finite-signal model and do not answer the authors' question, which is listed as open again (T2-29). The summary sentence now says that proofs are checked in Lean in whole or in part and that each entry says which. Open question T3-28 is retitled and its source corrected. Counts: 232 solved, 182 in full and 50 in part.

## v53.147, 28 December 2026, 06:36 UTC

Edition v53.147: New solved problem 246 (Graewe and Horst): round trips can be optimal when liquidating with instantaneous and persistent price impact, checked in Lean. Counts: 233 solved, 182 in full and 51 in part.

## v53.146, 28 December 2026, 06:32 UTC

Edition v53.146: Problem 243 (first-price auction learnability, stays part): the no-swap-regret theorem for all value laws whose equilibrium bid never rises by more than N-1 times the rise in value is now checked in Lean in general, the distance bound for fixed bids is checked for bounded values and any number of bidders, and a distance bound for the all-pay auction is added. Counts unchanged: 232 solved, 181 in full and 51 in part.

## v53.145, 28 December 2026, 06:27 UTC

Edition v53.145: New solved problem 245 (Lehmann): the 1 + a² bound for local optima with limited complementarity is best possible, and for a > 1 no finite economy attains it, checked in Lean. Counts: 232 solved, 181 in full and 51 in part.

## v53.144, 28 December 2026, 06:24 UTC

Edition v53.144: New solved problem 244 (Hann-Caruthers, Martynov and Tamuz): with Gaussian signals the chance of a wrong choice falls exactly at the order exp(-(2 sqrt 2 / sigma) sqrt(log t)), checked in Lean. Problem 63 is now checked in Lean for every interval partition, finite or infinite. Problem 243 (stays part): a distance bound for any number of bidders, and two further results on several lots and the all-pay auction. Counts: 231 solved, 180 in full and 51 in part.

## v53.143, 28 December 2026, 05:52 UTC

Edition v53.143: Problem 81 (stays part): two further statements checked in Lean, on fixed weighted sums of quadratic scores with four or more experts and two outcomes, and on finite sets of reports. Counts unchanged: 230 solved, 179 in full and 51 in part.

## v53.142, 28 December 2026, 05:43 UTC

Edition v53.142: Problem 243 (stays part) extended: under a no-swap-regret condition more value laws give only equilibrium, a reserve price is covered for fixed bids, and a weak distance bound is added. Lean checks three classes of laws, the reserve-price statement, and the bound for two bidders with uniform values; the general swap condition and the general bound are on paper. Counts unchanged: 230 solved, 179 in full and 51 in part.

## v53.141, 28 December 2026, 05:19 UTC

Edition v53.141: Problem 107 (stays part): one shape of loss, max(a(u), b(u) - y h(u)) with convex a and b and affine h, does not elicit conditional value at risk on the whole line, checked in Lean. Counts unchanged: 230 solved, 179 in full and 51 in part.

## v53.140, 28 December 2026, 05:17 UTC

Edition v53.140: Problem 99 (chance and common signals in market making) is now solved in whole: the converse the authors could not show does not hold in general (a Lean-checked example with a density positive on the whole interval), and it does hold when only one middle price fits. Counts: 230 solved, 179 in full and 51 in part.

## v53.139, 28 December 2026, 05:09 UTC

Edition v53.139: Problem 99 (stays part): when several middle prices fit, the answer can fail: a Lean-checked example with a density on three separate intervals has a mixed equilibrium with other, random quotes. Counts unchanged: 230 solved, 178 in full and 52 in part.

## v53.138, 28 December 2026, 05:04 UTC

Edition v53.138: Problem 20 (credibility and ex post IR) is now solved in whole: the two together can lower the seller's profit also when only the seller is protected, checked in Lean, under the usual meaning of credible. Problem 142: the repaired Theorem E.3 of the article is now checked in Lean, so only Theorem 5.1 is assumed. Counts: 230 solved, 178 in full and 52 in part.

## v53.137, 28 December 2026, 04:58 UTC

Edition v53.137: Problem 88 (stays part): for market makers whose conjugate cost is differentiable, budgets adding up now implies the angle condition also along price paths that reach the edge of the set of average payoffs, when the payoffs span at most a plane (checked in Lean). The table row of problem 88 is repaired. Counts unchanged: 230 solved, 177 in full and 53 in part.

## v53.136, 28 December 2026, 04:44 UTC

Edition v53.136: Consistency repair of the list of solved problems, with no change to any claim or label: the table in OPEN_PROBLEMS_SOLVED.md now has all 232 rows, two malformed rows are fixed, duplicate entries are removed, entries stand under the heading that matches their status, and the web page's row counter is corrected. Counts unchanged: 230 solved, 177 in full and 53 in part.

## v53.135, 28 December 2026, 04:34 UTC

Edition v53.135: Problem 242 (Liu, learning rate with asymmetric signals) is now solved in whole: both bounds are checked in Lean; existence of equilibrium is from the paper. Counts: 230 solved, 177 in full and 53 in part.

## v53.134, 28 December 2026, 04:26 UTC

Edition v53.134: Problem 200 (stays part): theorems 2 and 4 of the further results on instant arbitrage are now checked in Lean, together with theorem 1. Counts unchanged: 230 solved, 176 in full and 54 in part.

## v53.133, 28 December 2026, 03:37 UTC

Edition v53.133: Problem 243 (stays part), wording corrected: the repeated first-price auction with learning bidders is now checked in Lean as one theorem, including exponential weights with full information. For learners who see only their own payoff the regret bound is still cited. Counts unchanged: 230 solved, 176 in full and 54 in part.

## v53.132, 28 December 2026, 03:32 UTC

Edition v53.132: Problem 243 added, solved in part: when learning bidders find the equilibrium of a first-price auction (it replaces research card T2-68). The model of the learning rounds is assumed in Lean, a standard regret guarantee is cited, the last step for learners is on paper, and no speed of convergence is given. Problem 213 (stays part): the optimal revenue on the authors' Example 5.3 is now found exactly in Lean, and no finite protocol attains it. Counts: 230 solved, 176 in full and 54 in part.

## v53.131, 28 December 2026, 03:05 UTC

Edition v53.131: Research result, not a solved problem (card T2-68, first-price auctions): for F(x) = x^a on the unit interval, at least two bidders and ties split evenly, every no-regret play is the equilibrium if and only if a is at most one, checked in Lean. Counts unchanged: 229 solved, 176 in full and 53 in part.

## v53.130, 28 December 2026, 02:55 UTC

Edition v53.130: Problem 165 (Breon-Drish's conjecture) is now solved in whole: a continuous price depends on one linear mix only if the market clears in every state, and need not if it clears only with probability one, both checked in Lean. Research result, not a solved problem: a sufficient condition under which no-regret play in a first-price auction is the equilibrium (card T2-68). Counts: 229 solved, 176 in full and 53 in part.

## v53.129, 28 December 2026, 02:43 UTC

Edition v53.129: Research result, not a solved open problem: a sufficient condition for recursive (Epstein-Zin) utility to be unique when the state is unbounded, and an economy where it has a continuum of solutions (card T2-67; the Lean file covers the parts said on the card). Counts of solved problems are unchanged.

## v53.128, 28 December 2026, 02:39 UTC

Edition v53.128: Problem 241: the conjecture of Brandl, Huang and Jain that a planner cannot make social learning efficient for any signal law with thin tails is true (Lean-checked). Problem 242: Liu's asymmetric learning rate is the slower of the two consensus rates (part: paper proof, with the lower bound in Lean). Problem 200: its first further result is now checked in Lean without added assumptions; still solved in part. Counts: 229 solved, 175 in full and 54 in part.

## v53.127, 28 December 2026, 02:16 UTC

Edition v53.127: New result, not a solved stated problem: in a first-price auction whose bidders have no regret at any own value, and where the others' bids are independent of the own value, expected revenue is at least (sqrt N - 1)/(sqrt N + 1) times the expected second highest value (Lean-checked; card T2-66). Counts of solved problems are unchanged.

## v53.126, 28 December 2026, 02:14 UTC

Edition v53.126: Problem 201 (Lakner, Reed and Simatos, the free one-sided limit order book) gains limit theorems proved on paper: the answer depends on the price rule for the empty book, which the paper does not give, and the conjecture holds only when that rule drifts at the mean step. Not checked in Lean; the problem stays solved in part. Problem 218 (Milevsky and Salisbury, Conjecture 7) gains a second example, built from Gompertz laws and still artificial, and one positive case (two cohorts of one person), both Lean-checked; its title now says that uniqueness fails without further conditions.

## v53.125, 28 December 2026, 02:08 UTC

Edition v53.125: Problem 240: the folding score of every law-invariant coherent risk measure other than the expectation is finite (Huang and Wang, Remark A.6; Lean-checked with two published facts as assumptions). Problem 200: the statement withdrawn in v53.124 is restored with a repaired proof; the problem stays solved in part. New result, not a solved stated problem: search markets with a common pool of buyers have one steady state and every starting point leads to it (card T2-65). Counts: 227 solved, 174 in full and 53 in part.

## v53.124, 28 December 2026, 02:03 UTC

Edition v53.124: Correction to Problem 200: the statement that instant arbitrage exists whenever the gains of the candidate strategy at jumps are bounded (Theorem 3 of the further paper proofs, published in v53.123) is withdrawn, because its proof has a gap. A repair is under check. The other further results are unchanged; the problem remains solved in part.

## v53.123, 28 December 2026, 01:57 UTC

Edition v53.123: Problem 239: Conjecture I of Daley, Kreinin and Trengove on the mean wait in the GI/GI/1 queue is false (Lean-checked; the gap is tiny). Problem 111 now has Lean proofs of its main claims (lower bound, the exact value for alike buyers, and when the article's bound is reached with a common value law). Problem 165 is counted as solved in part again, because Lean covers only part of its results. Problem 194 is corrected: its constant-demand instance lies outside the paper's assumptions; an instance within them is proved on paper, and on other primitives both quantities can decrease. Problem 200 gains further paper proofs and a corrected citation. Counts: 226 solved, 173 in full and 53 in part.

## v53.122, 28 December 2026, 01:41 UTC

Edition v53.122: Two problems go from part to solved. Problem 165 (Breon-Drish): a continuous price depends on one linear mix if the market clears in every state, and need not if it clears only with probability one; a paper proof, with only its core step in Lean, and the printed definition was not read. Problem 111 (Zhang): the article's revenue bound for first-price auctions is reached only if all buyers always have the same value, and the least revenue is known exactly for alike buyers, where a small reserve price strictly raises it; paper proofs. Counts: 225 solved, 173 in full and 52 in part.

## v53.121, 28 December 2026, 01:32 UTC

Edition v53.121: Problem 238: the conjecture of Çetin and Waelbroeck that a fat-tailed limit order book needs enough competing insiders to have an equilibrium is false; with Pareto values a single insider has one (Lean-checked). The authors' formal calculation for a regularly varying marginal cost function is not examined. The entry moves from the open questions (T2-60) to the solved problems. Not refereed.

## v53.120, 28 December 2026, 01:26 UTC

Edition v53.120: New result: in the dynamic trading model of Sannikov and Skrzypacz a stationary linear equilibrium exists for every number of at least three large traders, all holding costs and every discount rate. The solution of the equations is Lean-checked; the step from them to an equilibrium is the article's Proposition 3, cited. Not refereed. It is not a solved stated open problem and is listed with the open questions.

## v53.119, 28 December 2026, 01:22 UTC

Edition v53.119: Two additions to the open questions. T2-60 (order book with competing insiders, Pareto values): an equilibrium exists with two insiders for tail index at least 1.84 and with any number for at least 2.2, and none exists at 1.5; computer-assisted, not Lean. T2-56 (Condorcet winning sets): k candidates suffice with at most 2^(k+1)-3 voters, so four suffice up to 29 voters; paper proof.

## v53.118, 28 December 2026, 00:58 UTC

Edition v53.118: Problem 142 goes from part to solved: on every strongly connected network nobody stays exactly undecided for ever (Lean-checked given two theorems of the article; the case of infinitely many people was already shown in substance in 2020). Addition to Problem 88, which stays solved in part: the condition is also necessary for log-partition cost functions, and, read word for word, it is not necessary outside the set of average payoffs. Counts: 224 solved, 170 in full and 54 in part.

## v53.117, 28 December 2026, 00:29 UTC

Edition v53.117: Problem 141 goes from part to solved: in the model of Malamud and Rostek (2017), equation (15), with inverses read as Moore-Penrose inverses, has at most one solution in every market, so there is never more than one equilibrium in demand schedules that are functions of the prices (Lean-checked from the equation). A solution need not exist, and if perfectly flat demands were admitted, which the article's definition excludes, some markets would have a second one. Counts: 224 solved, 169 in full and 55 in part.

## v53.116, 28 December 2026, 00:28 UTC

Edition v53.116: Addition to card T2-63: Corollary 2 of Rostek and Yoon (Econometrica 2021) does not hold as stated, in either direction between its statements (ii) and (iii); an ex post equilibrium exists exactly when the inverse covariance matrix is a sum of positive definite blocks, one for each exchange. Lean checks this from the traders' first-order conditions; the step from equilibrium to those conditions is not formalised.

## v53.115, 28 December 2026, 00:16 UTC

Edition v53.115: Addition under Problem 65: the same existence condition holds in the later model of Kyle, Obizhaeva and Wang in Trading in Crowded Markets (version of 17 February 2025), for 0 <= rho < 1. This extension is proved on paper, not in Lean; the journal version was not read. It is not a new entry.

## v53.114, 27 December 2026, 23:59 UTC

Edition v53.114: Problem 237: more volatility never raises the value of selling when the drift is unknown. This answers, for every prior, a conjecture of Ekström and Vaicenavicius (arXiv:1509.00686v1) and is now Lean-checked; the stochastic differential equation and the existence of Brownian motion are not formalised. The entry moves from the open questions (T2-55) to the solved problems. No priority is claimed.

## v53.113, 27 December 2026, 23:54 UTC

Edition v53.113: Correction to open question T2-56 (Condorcet winning sets): whether three candidates always suffice is no longer open. A manuscript of 23 November 2026 (hexagon:2611.00898v1, not checked by us) constructs an election in which they do not. Our bound for at most 13 voters is unchanged.

## v53.112, 27 December 2026, 23:10 UTC

Edition v53.112: A three-asset counterexample to the existence statement of Theorem 2 in Rostek and Yoon, "Exchange Design and Efficiency" (Econometrica 2021): with uncontingent schedules there is no symmetric linear equilibrium with strictly downward-sloping demand in every exchange for 3 to 8 traders. That the first-order conditions have no solution is Lean-checked; the step from equilibrium to those conditions is not formalised. The paper's main conclusions are unchanged by this example. It is listed with the open questions and is not counted among the solved problems.

## v53.111, 27 December 2026, 23:08 UTC

Edition v53.111: Conjecture I of Daley, Kreinin and Trengove on the mean wait in the GI/GI/1 queue is false for small interarrival variance. The gap is tiny. Paper proof with an interval-arithmetic certificate, checked by an independent AI reviewer; not machine-checked, not refereed, and we claim no priority. It is listed with the open questions and is not counted among the Lean-checked solved problems.

## v53.110, 27 December 2026, 22:45 UTC

Edition v53.110: Two rounds of communication suffice in a new family of bilateral trade instances: a partial result on the Efficient Communication Conjecture of Mao, Paes Leme and Wang (paper proof, independently checked by an AI agent; not machine-checked, not refereed). The conjecture remains open. It is listed with the open questions and is not counted among the Lean-checked solved problems.

## v53.109, 27 December 2026, 22:38 UTC

Edition v53.109: Problem 236: a Pareto optimal allocation of signed Choquet riskmetrics need not minimise any weighted sum of them, which answers no to a question of Lauzier, Lin and Wang, by a two-agent counterexample with contrived distortion functions (Lean-checked). We found no published answer (searched 28 December 2026). Totals: 223 solved, 167 in full and 56 in part; 10 disagreements.

## v53.108, 27 December 2026, 22:17 UTC

Edition v53.108: A paper proof that a conjecture of Çetin and Waelbroeck on competition among insiders in fat-tailed limit order books is false: one insider can have an equilibrium where the conjecture says none exists. Not machine-checked and not refereed. It is listed with the open questions and is not counted among the Lean-checked solved problems.

## v53.107, 27 December 2026, 22:04 UTC

Edition v53.107: A partial, computer-assisted result on selling several goods to one additive buyer: revenue can exceed 2.2007 times the better of selling separately and selling as one bundle, with a randomised mechanism, a small increase over the stated bound 2.19. Not peer reviewed; no priority is claimed. It is listed with the open questions.

## v53.106, 27 December 2026, 21:41 UTC

Edition v53.106: Problem 235: a closed mixture preorder always has a mixture-preserving multi-representation, a question left open by McCarthy, Mikkola and Thomas (Lean-checked in the convex-set form). On the open questions page, three paper proofs that are not machine-checked and have no human referee: Condorcet winning sets of three candidates with at most 13 voters (a part); stability of every stationary policy and the long-run discount condition for Borel state spaces; and two Radner equilibria with exponential utilities for the same data. No priority is claimed for these three. Totals: 222 solved, 166 in full and 56 in part; 10 disagreements.

## v53.105, 27 December 2026, 21:22 UTC

Edition v53.105: A paper proof that more volatility never raises the value of selling before a deadline when the drift is unknown, for every prior, a conjecture stated by Ekstrom and Vaicenavicius (arXiv 1509.00686v1). It is not machine-checked and has no human referee; the journal version and the authors' thesis were not read, so it may be known. No priority is claimed. It is listed with the open questions and is not counted among the Lean-checked solved problems.

## v53.104, 27 December 2026, 21:11 UTC

Edition v53.104: Problem 233, more: Lean now checks that for finite distributions in which every seller value above the lowest one trades beneficially with only one buyer value, the limit 1+1/e holds and cannot be improved, and that finite L-shaped distributions cannot give more. The problem stays part solved; the general gap between 1+1/e and e/(e-1) is open. No human referee; no priority is claimed.

## v53.103, 27 December 2026, 21:00 UTC

Edition v53.103: Problem 234: the conjecture of Jackson, Malladi and McAdams that a Bayesian learner in a chain of word of mouth is right at most 4/3 times as often as the best of three limited learners is true, and 4/3 is the best constant (Lean-checked). Also on the open questions page, as a paper proof that is not machine-checked: a part of the question whether markets with gross-substitutes buyers have optimal dynamic item prices. That question stays open. Totals: 221 solved, 165 in full and 56 in part; 10 disagreements.

## v53.102, 27 December 2026, 20:24 UTC

Edition v53.102: Problem 233, more: for distributions in which every seller value above the lowest one trades beneficially with only one buyer value, the limit 1+1/e is exact. A paper proof, not machine-checked, with no human referee; no priority is claimed. The general gap between 1+1/e and e/(e-1) stays open.

## v53.101, 27 December 2026, 20:13 UTC

Edition v53.101: Problem 233, part: for bilateral trade with correlated values, studied by Dobzinski and Shaulker, the welfare limit for deterministic Bayesian incentive-compatible mechanisms is raised from 1+ln2/2 to 1+1/e (Lean-checked). The gap to e/(e-1) is not closed. Not refereed; no priority is claimed. Totals: 220 solved, 164 in full and 56 in part; 10 disagreements.

## v53.100, 27 December 2026, 19:27 UTC

Edition v53.100: A paper proof that the CARA Nash equilibrium in the liquidation game of Schied and Zhang is unique, a question the authors stated as open. It is not machine-checked and has no human referee; only separate non-stochastic steps are in Lean. No published solution was found and no priority is claimed. It is listed with the open questions and is not counted among the Lean-checked solved problems.

## v53.99, 27 December 2026, 18:05 UTC

Edition v53.99: Problem 231: the repository of the note and the Lean proofs now has release v1.1.0, which contains the classification, archived at doi:10.5281/zenodo.25694356. No priority is claimed.

## v53.98, 27 December 2026, 17:55 UTC

Edition v53.98: Problem 231, a correction of one sentence: among the cases with b majorised by a and max b = max a, those with b a permutation of a are not open, since the inclusion holds there trivially. Only the cases with b not a permutation of a are not decided.

## v53.97, 27 December 2026, 17:50 UTC

Edition v53.97: Problem 231, more: Lean now checks that the inclusion of Chen, Liu, Liu and Wang between aggregation sets holds for all marginals with decreasing densities only when the doubly stochastic matrix is a permutation, and that one strictly decreasing marginal law serves every n when max b is below max a. A total variation bound is a lower bound only. Proofs and Lean files are by AI, not refereed, and no priority is claimed.

## v53.96, 27 December 2026, 17:10 UTC

Edition v53.96: Problem 211 and section 5.8 of Going Wrong: with the degree theorem as a hypothesis (not formalised), Lean now checks that some open set of beliefs has at least three equilibria, for equal tolerances in the cases named there and, with suitable tolerances, for every number of agents from four on with at least three states. The files are in companion release v1.4.0, Zenodo DOI 10.5281/zenodo.25693270. The companion no longer lists a paper proof for two states as part of its contents.

## v53.95, 27 December 2026, 17:01 UTC

Edition v53.95: Problem 231: a short note and the Lean proof are now also published as a repository of their own, with release v1.0.0 and the Zenodo DOI 10.5281/zenodo.25693128. The statement and its limits are unchanged, and no priority is claimed.

## v53.94, 27 December 2026, 15:52 UTC

Edition v53.94: Problem 230, more: among symmetric proper scoring rules with a fixed learning rate, the best constant of deterministic weighted majority with truthful experts is 1/(1 - m/2), about 3.19, approached as the learning rate tends to zero and with many experts. Lean checks the lower bound for every such rule and a rule that reaches it in the limit. Asymmetric rules, time-varying learning rates and randomised algorithms are open, so the question of the paper is answered only in part.

## v53.93, 27 December 2026, 15:40 UTC

Edition v53.93: Problem 229, a second Lean proof: the equivalence of the two pooling properties for S-distortion risk measures, now checked for every class of loss sequences between finite mixtures of independent identical ones and exchangeable ones. For continuous distortion functions the equivalence is already in Theorem 5 of the paper; the result is modest. Problem 211: a correction of two references. The manuscript that proves some of the steps on paper is not part of the v1.3.0 release and is not yet public.

## v53.92, 27 December 2026, 15:34 UTC

Edition v53.92: Problem 211 and Section 5.8 of the monograph: with equal risk tolerances, for seven or more agents and at least four states, or five or more and at least five, a non-empty open set of beliefs has at least three equilibria. This is a proof on paper and is not machine-checked. It is not shown for the beliefs of the Lean examples, and it rests on the cited degree theorem, Sard's theorem and the equivalence of the equations with Nash equilibrium. The argument is published with the Lean files.

## v53.91, 27 December 2026, 15:21 UTC

Edition v53.91: Problem 211, more: with equal risk tolerances there can be more than one equilibrium for seven or more agents with at least four states, and for five or more agents with at least five states; nine or more agents were open before. Lean checks an equilibrium with a negative Jacobian determinant; the step to a second equilibrium uses the degree theorem, and the description of equilibrium by equations is a theorem of Anthropelos and Kardaras; both are cited and not formalised. The new Lean file goes beyond release v1.3.0 of the companion repository. Section 5.8 of the monograph is brought up to date.

## v53.90, 27 December 2026, 15:16 UTC

Edition v53.90: Problem 232: a conjecture of Nutz and Zhang on reward design in risk-taking contests (Remark 3.13(b)) is false as stated. At target rank 2 with four or more players, one prize can do better than two. The conjectured lower bound does hold for target ranks of 3 and more, and for rank 2 with three players. The equilibrium and the formula for the objective are taken from the paper. A modest to fair result. Totals: 219 solved, 164 in full and 55 in part; 10 disagreements.

## v53.89, 27 December 2026, 15:11 UTC

Edition v53.89: Problem 231: Conjecture 1 of Chen, Liu, Liu and Wang on quantile mixtures and the sets of laws of sums is false, already in its weakest form (iii), for every n >= 2 (Lean-checked). A refutation was announced earlier by Zixuan He (Zenodo 10.5281/zenodo.24669509, 30 November 2026); that record has since been removed and we have not seen its content, so we claim no priority. The method is elementary, and the consequences beyond the Lean statement are arguments by hand. Totals: 218 solved, 163 in full and 55 in part; 10 disagreements.

## v53.88, 27 December 2026, 14:52 UTC

Edition v53.88: Problem 227, more: the rate is now settled in the case without hedging, G = {0}. For bounded F the plug-in error of a q-regular risk measure is at most a constant times N^(-min(1/q, 1/2)), and Lean now also checks that for every q > 1 some q-regular risk measure attains this exponent, which earlier editions gave as an argument on paper. The result is modest and the proof is short and elementary. The hedged functional of Theorem 2.2 is not treated.

## v53.87, 27 December 2026, 14:46 UTC

Edition v53.87: Chapter 5 of the monograph now says, in Section 5.8, whether a game among a few large traders who share risk has only one equilibrium, a question that Anthropelos and Kardaras (2017) left open (Problem 211). With three traders, and with four of equal risk tolerance, there is exactly one; from four traders on there can be several, and equal tolerances do not rule this out for five to eight traders and enough states. The section says which parts Lean has checked and which rest on cited theorems or on paper. No new results.

## v53.86, 27 December 2026, 12:12 UTC

Edition v53.86: Problem 211, more: equal risk tolerances do not force uniqueness. With five to eight agents and enough states (five agents and at least six states, six and at least five, seven or eight and at least four) there are beliefs with at least two equilibria. Lean checks an equilibrium with a negative Jacobian determinant; the step to a second equilibrium uses the degree theorem cited in the paper and is not formalised. Nine or more agents and the smaller cases are open. The companion repository is cited at release v1.3.0.

## v53.85, 27 December 2026, 11:46 UTC

Edition v53.85 publishes one result that passed the checks. Problem 230: for truthful experts under the spherical scoring rule the constant of deterministic weighted majority is exactly 2 + sqrt 2, as Roughgarden and Schrijvers bounded it from above; it is tight only as the number of experts grows, with a learning rate fixed over the horizon. Totals: 217 solved, 162 in full and 55 in part; 10 disagreements.

## v53.84, 27 December 2026, 11:21 UTC

Edition v53.84 publishes eleven results that passed the checks. Problems 219 and 220: the allocation that Brooks and Du asked for exists for every number of bidders, and a monotonicity conjecture of their 2020 working paper is false. Problem 221: under the quadratic core payment rule a price can rise faster than the bid. Problem 222: a sequence of Doumas is decreasing. Problems 223 and 224: Janson's Conjecture 7.19 is true and alpha(n) is not o(n). Problem 225: a price of anarchy on rings comes arbitrarily close to 2. Problem 226 (part): sequential proportional approval voting keeps a linear proportionality degree, up to a constant factor. Problem 227: a convergence rate of Bartl and Tangpi cannot be improved as asked. Problem 228: Conjecture 3 of the arXiv version 4 of a paper on sequential machine scheduling is false; the journal version was not read. Problem 229: two pooling properties of rating criteria are equivalent for S-distortion risk measures. Problem 211: the equilibrium is unique for three agents on any probability space, and for four agents with equal risk tolerances; with four or more it can fail to be for some risk tolerances and beliefs. Disagreement 10: a numerical non-existence statement in an appendix of Fardeau (2024) is false. Totals: 216 solved, 161 in full and 55 in part; 10 disagreements.

## v53.83, 27 December 2026, 09:28 UTC

Edition v53.83 publishes three results that passed the checks. Problem 216: the conjecture of Giambartolomei, Mallmann-Trenn and Saona that single-threshold rules give no constant factor on decreasing hazard rate horizons holds; our extension to every stopping rule, which the paper does not claim, holds too. Problem 217: Conjecture 4.2 of Hegarty, Martinsson and Wedin on honest tournaments is false at four players. Problem 218 (part): the uniqueness part of Conjecture 7 of Milevsky and Salisbury is false as printed, for an artificial mortality law; Gompertz mortality stays open. Totals: 205 solved, 151 in full and 54 in part.

## v53.82, 27 December 2026, 09:08 UTC

Edition v53.82 publishes four results that passed the checks. Problem 208: Conjecture 3.2 of Halpern, Kehne and Tucker-Foltz is false, and buyer welfare is at most 29/168 over all finite interval partitions (our own bound); earlier editions described that conjecture wrongly. Problem 214 (the monograph's OP-2.5, P6) is now whole. Problem 211: for three agents on a finite state space the equilibrium is unique, a partial result. Totals: 202 solved, 149 in full and 53 in part; 9 disagreements. The same edition brings in an approved revision of the public text: what was known before is stated, the solved problems are presented as an archive that tests the method, several claims are narrowed, and the Introduction has a new starting paragraph.

## v53.81, 26 December 2026, 19:43 UTC

Edition v53.81 runs a site-wide consistency sweep across `README.md`, all top-level `docs/*.html` pages, and `docs/chapters/index.html`: brings every page footer and current-state header to `v53.81` (leaving historical release logs untouched), updates the [Open questions](../docs/open-questions.html) generation marker and removes a stray adverb, and confirms live totals (204 entries = 202 solved: 147 whole, 55 part; plus 2 earlier), #211 companion repo links, zero em dashes, and zero escaped attribute quotes.

## v53.80, 26 December 2026, 19:39 UTC

Edition v53.80 reorganizes `README.md`, [Overview](../docs/index.html), [Results](../docs/our-results.html), and [Open problems solved](../docs/solved-problems.html) into three scientific significance tiers (**Flagship Breakthroughs**, **Major Partial Results & Sharp Bounds**, and **Full Archive**) preceded by a concise *Why these results matter* introduction, keeping all anchors, row IDs, and totals unchanged (204 entries = 202 solved: 147 whole, 55 part; plus 2 earlier). Links #211 to the standalone public companion repo [risk-sharing-nonuniqueness](https://github.com/sebthedoc/risk-sharing-nonuniqueness) (release `v1.0.0`), notes that the prose `|Ω| = 2` uniqueness proof is not yet formalized in Lean, and flags #214's full-regime extensions as awaiting final independent Statement Check (still counted as Part).

## v53.79, 26 December 2026, 17:26 UTC

Edition v53.79 upgrades [Problem 211](../docs/solved/ak-4agent-disproof.html) (Anthropelos and Kardaras 2017, *Finance and Stochastics* 21(3):815-865, Sec. 3.4) from **Part** to **Whole** (202 solved: **147 whole, 55 part**, plus 2 earlier). The self-contained Lean 4.36.0 proof `AKDisproofFull.lean` (2,805 lines, standard axioms only, zero numerical gap) proves the existence of three pairwise distinct Nash risk-sharing equilibria for a 4-agent, 3-state CARA game satisfying every printed equation of Propositions 3.5-3.6, completely disproving universal uniqueness for three or more agents while keeping companion `Main.lean` (`det(J_r) < 0`). The narrower sub-case `n = 3, |Ω| ≥ 3` remains open.

## v53.78, 26 December 2026, 17:15:03 UTC

Edition v53.78 adds three newly gate-cleared open-problem results (bringing totals to 202 solved: 146 full, 56 partial, plus 2 answered earlier) and one major companion Lean upgrade. Problem 213 (Babaioff, Kleinberg and Paes Leme, EC 2012, Open Problem 5.1 / Example 5.3) determines the exact closed-form peeling optimum for uncommitted buyers with no positive transfers and proves the corresponding convex dual certificate, while leaving the general characterization and algorithmic decidability open. Problem 214 (Monograph OP-2.5, P6) unconditionally closes the entire strict interior positive-product correlation regime across all eight sign patterns in Lean, leaving the negative-product regime open. Problem 215 (Quint and Weretka 2022 draft, Conjecture 1) refutes the convergence conjecture for learning price impact with non-quadratic utility via an explicit three-trader attracting two-period cycle. Problem 202 (Cespa and Vives 2012) adds a companion nested intermediate-value proof showing two distinct positive linear equilibria strictly inside Footnote 23's simulation box, including one with reversed ordering of the price-information ratios and lower price responsiveness than implied by expectations.

## v53.77, 26 December 2026, 17:11:30 UTC

Edition v53.77 adds two new partial solved open problems cleared by both independent gates with no earlier answer found (bringing totals to 199 solved: 145 full, 54 partial, plus 2 answered earlier) and two companion Lean upgrades. Problem 211 (Anthropelos and Kardaras 2017, Section 3.4) disproves uniqueness of Nash risk-sharing equilibrium for four CARA agents across three states, with an exact rational certificate of negative restricted Jacobian determinant and three distinct strictly interior equilibria verified to 100 digits (the three-agent case remains open). Problem 212 (Frongillo 2025, Section 6.2) formalizes the discrete and finite-horizon algebraic core of game-theoretic minimax duality, including full-support two-point atom laws, finite kernel pasting, and superhedging-gap counterexamples. Problem 208 adds companion SharpKL.lean proving the unconditional two-sided surplus bound U <= 533/2646 < 3/14 for all finite partitions of [0, 1] (closing 30.84% of the gap to 29/168), and Problem 206 adds companion LowerTW.lean with exact n = 2, n = 3 closed forms and rational recurrence certificates for n = 4, 5, 10. A third wave-219 candidate (Back, Cocquemas, Ekren and Lioui 2021, non-truncated lognormal model) was already published in full as Problem 152 (whole, v53.36), so it was intentionally neither double-counted nor overwritten.

## v53.76, 26 December 2026, 16:57:33 UTC

Edition v53.76 adds three new partial solved open problems, each cleared by both independent gates with no earlier answer found (bringing totals to 197 solved: 145 full, 52 partial, plus 2 answered earlier). Problem 208 (Halpern, Kehne and Tucker-Foltz 2022, Conjecture 3.2) proves the complete unrestricted one-sided k x 1 buyer-signaling surplus ceiling (approaching 29/168 strictly from below along the uniquely optimal dyadic Zeno partition) and includes the unconditional unrestricted 2 x 2 bound of 11/64, while the full two-sided k x l theorem remains open. Problem 209 (Anderson and Holmberg 2023/2024, Section 2.4) maps a structural split in affiliated-signals uniform-price multi-unit auctions: diagonal uniqueness survives for two bidders and any finite number of discrete signals, while for three bidders a strictly affiliated prior with weakly increasing values v = (1, 1, 3, 5) produces a continuum of distinct symmetric equilibria at r = 1/4, and strictly increasing values admit no strictly increasing symmetric pure equilibrium whenever r differs from 1/2. Problem 210 (Luo and Wolitzky 2026, Section 5) verifies the core real-valued Bayesian and incentive-compatibility inequalities for correlation-free pure play with N = 2 and three signals, arbitrary-N unanimity cascades, and the N = 3 non-unanimity deviation obstruction (noting a minor d = 2 versus d = 3 delay-exponent slip that leaves the existential threshold and witness unaffected).

## v53.75, 26 December 2026, 16:44:08 UTC

Edition v53.75 upgrades three already-live solved open problems with newly gate-cleared Lean 4.36 + Mathlib formalizations (totals unchanged at 194 solved: 145 whole, 49 partial, plus 2 answered earlier). Problem 198 (Oki and Sato 2026, Problem 6.2 with convex hull) moves its entire continuous R x R disproof into Lean using connectedness on the open triangle and Mathlib's convexHull_pair, removing the remaining on-paper bridge while leaving non-polyhedral convex potentials open. Problem 197 (Lukkarinen and Pakkanen 2016, Open Question 2.14) adds a companion formalization proving deterministic Gronwall bounded-variation sufficiency and a sharp sequence-level c = 1 turnover phase transition. Problem 207 (Sasaki 2026, pp. 58-59) upgrades to Round 3, certifying 5x5 and 6x6 strictly dominated supermodular Prisoner's Dilemma witnesses with gaps exceeding 1/2 and 2/3 over their full continuous simplices plus a general bilinear lower bound, alongside an exact Python-verified N = 10 witness with gap about 0.7829.

## v53.74, 26 December 2026, 16:40:58 UTC

Edition v53.74 adds two new partial open-problem results, each cleared by both independent gates with no earlier answer found. Problem 206 (Tang and Wang 2026, Section 6) verifies an exact rational certificate for the asymptotic 2-level recurrence (vCert = 3292309/2000000, yielding conditional upper bound rho* <= 2000000/3292309 < 10000/16461) across all integers m >= 2 and real t >= 0 in Lean 4.36 + Mathlib, closing 99.25% of the gap to the exact 2-level recurrence supremum; the analytic global adversary reduction for general n remains open. Problem 207 (So Sasaki 2026, pp. 58-59) publishes the gate-verified Round-2 formalization of exact zero-noise, private-seed 3x3 and pure-integer 4x4 strictly dominated supermodular Prisoner's Dilemma self-confirming similarity equilibrium witnesses with continuous simplex strict global-maximiser certificates over all of Delta_3 and Delta_4, plus a 4x4 stepping-stone witness beating the 2-action PD threshold (2/5 < 25/56); positive noise, finite-T overlap bounds, shared seeds, general M >= 3 bounds, learning foundations, and history-dependent play remain open.

## v53.73, 26 December 2026, 16:33:17 UTC

Edition v53.73 adds two new partial open-problem results, each cleared by both independent gates with no earlier answer found, and upgrades three previously published partial results. Problem 204 (Cvitanic, Prelec, Radas, and Sikic 2026) constructs an explicit smooth strictly incentive-compatible truth serum for binary types and every number of players n = N + 1 >= 3 with a genuinely N-way matching bonus in Lean 4.36 + Mathlib (full iff characterization and m >= 3 remain open). Problem 205 (Zachariadis and Yang 2026, OA.5.4) formalizes the finite two-good LP-relaxation parallelogram swap, pointwise four-gap domination, and discrete Hellinger/TV/Le Cam shift inequalities (continuous measure theory, Step 3 constant C_s, and rough interior densities remain open). Upgrades strengthen Problem 200 to continuous-R singular L^1 Gronwall uniqueness with an s^(-1/2) drift specialization, Problem 201 with upper-side structural bounds for lastPrice/reset0 and parametric unbounded-gap families backed by 67,200 simulated paths, and Problem 203 to Round-4 adjugate-nullspace cancellation identities with all 5/5 critical continuous boxes certified (68/68 sub-boxes including boundary_1e-30 unsplit).

## v53.72, 26 December 2026, 16:16:28 UTC

Edition v53.72 adds two new partial open-problem results, each clearing both independent verification gates with no earlier answer found. Problem 202 (Cespa and Vives 2012) formalizes general pole-free period-2 and boundary-sign lemmas plus an exact-rational Poincare-Miranda edge-sign certificate in Lean 4.36 + Mathlib for an interior parameter tuple with negative a_1, negative alpha_P1, reversed rho_1 < 0 < 1 < rho_2, and all ten second-order conditions strictly positive (with both detM and h1_11 formula bugs fixed and re-confirmed; global N=3 existence, 2D Poincare-Miranda, and the eq. A.46 derivation remain outside Lean). Problem 203 (Monograph OP-2.6, Law 2g) upgrades the Lean 4.36 + Mathlib proof to R and Q for exact delta = epsilon^(1/4) rescaling invariance and asymptotic positivity under an assumed remainder bound |rho_k| <= delta, paired with outward-rounded overlapping interval certification of the local minimum near epsilon = 5.6e-7 (256/256 pass); continuous positivity on boundary_1e-30, the continuous remainder bound on (0, 1e-30], and all 119 gaps remain open.

## v53.71, 26 December 2026, 16:07:35 UTC

Edition v53.71 adds three new partial open-problem results, each clearing both independent verification gates with no earlier answer found. Problem 199 (Barzykin, Bergault, and Gueant 2023) upgrades the barrier, stationary zero-impact ODE, and terminal-corner regularity failures to continuous-R Lean 4.36 + Mathlib while keeping the full finite-horizon PDE with market impact and jumps numerical. Problem 200 (Karatzas and Kardaras 2007, Remark 3.17) rules out zero-cushion instant arbitrage on paper for 1D quasi-left-continuous semimartingales with uniform two-sided jump-support lower bounds and checks the discrete algebraic core in pure Lean 4.36. Problem 201 (Lakner, Reed, and Simatos 2017, Section 6) formalizes the discrete/combinatorial core for empty-book rules bounded by the past infimum in pure Lean 4.36, leaving the continuous-time weak-convergence bridge on paper and five alternative conventions numerical.

## v53.70, 26 December 2026, 15:44:39 UTC

Edition v53.70. Oki and Sato (2026, arXiv:2604.10563v3, Problem 6.2) asked whether ascending auctions with general buyer-specific payment frictions admit a polyhedral convex potential function and positive direction map. Problem 198 gives a negative answer even with the convex hull included in condition (i), via a two-good, three-buyer market with linear non-separable payments and a 2-row Farkas contradiction (finite/rational market properties and Farkas algebra checked in pure Lean 4.36; real-analysis bridge proved on paper).

## v53.69, 26 December 2026, 15:40:38 UTC

Edition v53.69. Lukkarinen and Pakkanen (2016, Open Question 2.14) asked which conditions on a positive, continuous non-semimartingale exclude finite-variation arbitrage without borrowing or short selling. Problem 197 (Part) gives a Lean 4.36-verified continuous-time counterexample showing that zero quadratic variation and finite p-variation for every p > 1 do not suffice, while a full characterization for general non-deterministic processes remains open.

## v53.68, 26 December 2026, 15:27:53 UTC

Edition v53.68. The disagreements page is redesigned into a scannable, searchable index table with 8 standalone subpages under `docs/disagreements/`, preserving every citation, theorem statement, counterexample witness, caveat, and verification link verbatim.

## v53.67, 26 December 2026, 15:01:00 UTC

Edition v53.67. The open-questions list is synced with v53.66 and v53.65: De Meyer and Fournier (2017) item T2-02 now marks Q1 as solved and verified in Lean 4.36 (Problem 196, Part) with only Q2 still open, and goal T1-3 now records that all 23 main results have Lean 4.36-checked math.

## v53.66, 26 December 2026, 14:56:00 UTC

Edition v53.66. De Meyer and Fournier (2017) asked whether every sequence of equilibria in their risk-averse asymmetric-information trading game converges to the same continuous martingale of maximal variation (Q1), and whether the same dynamic holds for more general price-based mechanisms (Q2). Q1 is now answered yes in Lean 4.36 (all 15 axiom checks depend only on standard Lean axioms, and an independent search found no earlier answer), while Q2 remains open because it has no formal definition in print.

## v53.65, 26 December 2026, 14:53:50 UTC

Edition v53.65. Upgraded all 22 Lean 4.36 core theorem formalizations in Wave 3: six theorems (Results 6, 7, 17, 18, 21, and 23) now hold pure `PASS` verdicts, and the remaining 16 were strengthened with tighter uniqueness, boundary, ODE, and Gaussian bridge proofs. Across all 22 core files (together with Result 4 checked in full), 851 `#print axioms` checks depend only on standard Lean axioms, with zero errors, warnings, or gaps, while Result 8 remains flagged as refuted on market data.

## v53.64, 26 December 2026, 14:50:08 UTC

Edition v53.64. Rewrote this release history into a plain-English research changelog so readers can see at a glance what was proved in Lean, which published claims were challenged, which open problems were solved, and what empirical tests found in each edition. Raw file counts, line counts, and checksums now live in the linked GitHub release notes, while every earlier edition and UTC timestamp remains intact.

## v53.63, 26 December 2026, 14:47:41 UTC

Edition v53.63. Published Wave 2 of our pre-registered public-data empirical tests: Binance perpetual-to-spot funding pass-through (Test 3A), daily FRED macro and credit regimes (Test 3B), and 5-minute Binance-Coinbase spot gaps (Test 4), backed by a 10,000-panel Monte Carlo power suite and moving-block bootstrap stress tests. Confirmed predictions include funding pass-through, wider stress-regime credit spreads, and the fact that apparent spot-gap profits disappear with a one-bar lag. Across five independent datasets, fixed-amount closing is now refuted five times out of five in favor of proportional closing.

## v53.62, 26 December 2026, 14:45:57 UTC

Edition v53.62. Published three new disagreements with Lean-checked counterexamples: Yan, Yang, Zhang, and Zhou (2025, *Kyle Meets Friedman*, Proposition 6), Lauzier, Lin, and Wang (2025/2026, *Risk sharing, measuring variability, and distortion riskmetrics*, Theorems 4(ii) and 3), and Kadan and Manela (2026, *The Value of Information: A Puzzle*, eqs. 23 and 24). This brings the public disagreements register to eight entries, covering all five ready wave-217 audit items while leaving all 23 main results unchanged.

## v53.61, 26 December 2026, 14:34:08 UTC

Edition v53.61. Completed Lean 4.36 coverage of all 23 main results by adding core formalizations for Results 19 through 23: minimum wait for proof, two harmless causes combining to keep a price wrong, smaller mistakes lasting longer, the cheapest way to pay correctors, and orders moving a price when nobody knows. Every core-Lean page notes which continuous-time or stochastic steps remain outside Lean. Result 8 remains flagged as refuted on data even though its mathematical core is machine-checked.

## v53.60, 26 December 2026, 14:30:27 UTC

Edition v53.60. Published Lean 4.36 core formalizations for Results 5, 10, 13, 17, and 18 (why returns alone cannot certify a price, the ceiling on knowledge earnings, when a wrong price stands still, recurring mistakes without new causes, and why no bet pays on a fast-growing error). This brought Lean-checked coverage to 18 of the 23 main results, with unformalized bridges documented on each theorem page.

## v53.59, 26 December 2026, 14:25:34 UTC

Edition v53.59. Published Lean 4.36 core formalizations for Results 15 and 16 (how correctors live on wrong prices, and how an error can end simply because traders expect it to end), finishing the first formalization batch and reaching 13 of 23 main results with Lean-checked math. Audit checks also confirmed that a formula flagged in plain-text extraction on Result 16 was already correct in the live page.

## v53.58, 26 December 2026, 14:23:53 UTC

Edition v53.58. Published Lean 4.36 core formalizations for Results 8 and 11 (more money leading to slower halving, and why nearly free trading still allows price jumps), reaching 11 of 23 main results with Lean-checked math. Result 8 keeps its prominent refuted-on-data status because its empirical closing-speed prediction failed both closed-end fund evidence and our hourly crypto spot test.

## v53.57, 26 December 2026, 14:22:12 UTC

Edition v53.57. Published Wave 1 of our pre-registered public-data empirical tests: hourly cross-exchange crypto spot gaps (20 pairs across Binance, Coinbase, and Kraken) and 5,005 resolved binary prediction markets (Kalshi and Polymarket). Crypto data refuted fixed-amount closing (proportional closing fit instead) and showed that same-bar arbitrage profits vanish with a one-hour lag, while prediction markets gave mixed results on strict calibration clauses. Also added the Lean 4.36 core formalization for Result 12 (more frequent trading can leave a price less right).

## v53.56, 26 December 2026, 14:18:36 UTC

Edition v53.56. Published disagreement #5 with a Lean-checked counterexample: Moallemi, Robinson, and Zhu (2026, *Uniform-Loss Automated Market Making for Prediction Markets*, Theorem 10 and Proof B.6). Also added the Lean 4.36 core formalization for Result 7 (cost and risk, rather than mistake size, can set the error), bringing Lean coverage to 8 of 23 main results.

## v53.55, 26 December 2026, 14:16:25 UTC

Edition v53.55. Published disagreement #4 with a Lean-checked counterexample: Ostrizek and Sartori (July 2026, *The Noise is in the Mind: Existence of Trading Equilibria with Transparent Prices*, Theorem 1). Also added Lean 4.36 core formalizations for Results 2, 6, and 9 (hard-to-beat yet wrong prices, gaps too slow to correct, and why timing of corrector pay matters), reaching 7 of 23 main results.

## v53.54, 26 December 2026, 14:14:25 UTC

Edition v53.54. Started systematic Lean 4.36 core formalization of the main monograph theorems by publishing Results 1, 3, and 14 (mean-square error settling at twice correction cost, abrupt breakdown to the worst price, and more correction keeping a price wrong). Introduced distinct badges separating core-Lean proofs from Result 4's full Lean proof and explicitly listing unformalized bridges.

## v53.53, 26 December 2026, 13:55:20 UTC

Edition v53.53. Clarified on the Swarm architecture page that only the coordination layer runs on one host machine, while research and Lean verification workers can spread across multiple connected or community-lent machines limited mainly by CPU and memory.

## v53.52, 26 December 2026, 13:53:27 UTC

Edition v53.52. Upgraded all 23 standalone theorem pages with full proofs, formatted formulas, and inline diagrams so readers can inspect each argument directly on the site. Placed the key Result 1 and Result 3 diagrams inside their overview cards on the Results page and tightened the Swarm team diagram.

## v53.51, 26 December 2026, 13:43:49 UTC

Edition v53.51. Added a top-level architecture diagram and brief overview to the Swarm page showing how the coordinator, human-attention inbox, watcher, research leads, and parallel worker teams fit together, keeping all earlier diagrams and prose intact.

## v53.50, 26 December 2026, 13:42:10 UTC

Edition v53.50. Rewrote the Swarm page into a readable engineering essay explaining how the autonomous research swarm is built and run, consolidating fragmented notes into six clear sections while keeping all real metrics, diagrams, and incident logs.

## v53.49, 26 December 2026, 13:37:47 UTC

Edition v53.49. Expanded the Call for Empirical Tests into a guide covering nine market and dataset families so outside researchers have concrete ways to try to refute the theory. Added technical architecture diagrams to the Swarm documentation.

## v53.48, 26 December 2026, 13:35:19 UTC

Edition v53.48. Rebuilt the Open Questions page into a searchable master list of 105 verified open problems, partial proofs, and empirical or formalization tasks organized across four priority tiers. Streamlined the Take Part page to focus on how researchers and compute donors can contribute.

## v53.47, 26 December 2026, 13:30:59 UTC

Edition v53.47. Published the Funding and Competing Interests page, enriched all 23 standalone theorem subpages with deeper context, and unified the top navigation bar across the site so Disagreements, Empirical tests, and Funding are reachable from every page.

## v53.46, 26 December 2026, 13:25:14 UTC

Edition v53.46. Launched the Call for Empirical Tests inviting researchers with market data to test and try to refute the theory's prepared predictions, openly stating which predictions had already failed (including closing speed). Linked it from the overview, Results, and Take Part pages.

## v53.45, 26 December 2026, 13:14:29 UTC

Edition v53.45. Redesigned the Results page into a scannable overview grouped into four themes with a verification status bar and key diagrams. Gave each of the 23 main results its own standalone subpage preserving full formulas, proof links, verification records, and caveats.

## v53.44, 26 December 2026, 13:01:26 UTC

Edition v53.44. Added one more solved open problem (Dindo and Massari, 2020, problem 195) and linked 182 of 184 solved-problem subpages directly to their corresponding monograph chapters. Tightened the Open problems solved summary and fixed table column spacing.

## v53.43, 26 December 2026, 12:39:43 UTC

Edition v53.43. Added eight new Lean-checked solved open problems (187 to 194, including one partial result) and incorporated the three v53.42 entries (184 to 186), giving each problem its own subpage. Launched the Disagreements with published statements page with the first three Lean-checked counterexamples and separated the full solved-problems list from the main Results page.

## v53.42, 26 December 2026

Edition v53.42 settles three more questions that other researchers left open in print. It also gives a fuller answer to one that is already in the collection. Lean has checked the statement of each answer.

- *An honest trader against an insider* (Elizalde and Escudero, SIAM Journal on Financial Mathematics, 2022; page 10 of arXiv 2106.10033v2). There is no best horizon: if the two are compared after a fixed share of the horizon, the chance that the honest trader is ahead is the same for every length of the horizon, and it is always below one half. The best horizon seen in the paper belongs to its lower bound. The formula for the difference in wealth is taken from the paper.
- *How many collateral rates are traded* (Geanakoplos, The Leverage Cycle, 2009, page 22 of Cowles Foundation Discussion Paper 1715). The conjecture says that robustly much fewer collateral rates are traded than there are states or types of agents. If "much less" means at most a fixed share below one, it does not hold in general: for every number S of states from two up, an open set of economies has an equilibrium in which S - 1 different rates are traded. Other equilibria of these economies are not excluded.
- *A flat fee for private trades* (Nakamura, 2026, page 6 of arXiv 2605.19742v4). We give all equilibria for every fee. The fee that just pays for the privacy never keeps an informed trader away. A larger fee does, first in part and then completely. Noise traders pay the fee and always trade, as in the paper.

Fuller answer:

- *Gold and bubbles* (problem 166: Tirole, Econometrica, 1985, page 1511). Lean now also checks an economy with the same swing of the interest rate in which condition (7) of the article holds at every wage. Until now it was shown only from a certain wage on. That the curvature of the whole utility is bounded is shown on paper and not in Lean.

Problem 56 (Gerhold and Gülüm), which Zhiyuan Liu answered before us, now also gives credit for a related theorem in the first version of Liu's paper. Problem 173 (Čertík) now names a paper by Henry Chan Jung on a part of another question of the same list.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.41, 26 December 2026

Edition v53.41 settles three more questions that other researchers left open in print, and a part of a fourth. Lean has checked the statement of each answer.

Correction: *How large trading costs must be for calm trading* (problem 93: Cordoni and Lillo; page 30 of arXiv 2004.03546, version 4) had been answered before us, by Zhouding Liu on 5 November 2026 ([10.5281/zenodo.23974653](https://doi.org/10.5281/zenodo.23974653), Corollary 9.1). Our search had missed this paper. The page now names Zhouding Liu first and says that we came to the answer later and have not checked the proof there. The problem keeps its number, but we no longer count it among the problems that we have solved.

One sentence is new in problem 160 (Grossman and Stiglitz, Conjecture 6): it tells what the authors wrote in their Reply of 1982 to a comment on the article.

- *How strongly traders answer to the price* (Anthropelos, Kardaras and Vichos, Mathematical Finance, 2020; footnote 3 on page 16 of arXiv 1707.05096v2). The conjecture is true: in the game of submitted elasticities there is exactly one Nash equilibrium for any betas, with at least two traders and a total exposure that is not zero. The best response to an infinite elasticity is given by equation (2.6) of the paper; without that rule there can be several.
- *Risk measures that depend on the law only* (Fadina, Liu and Wang, Finance and Stochastics, 2024; Remark 1 on page 13 of arXiv 2110.10792v2). The two weaker forms of law invariance together give the strong form on every measurable space, not only on standard Borel spaces.
- *The risk of an absolute value* (Huang and Wang, Finance and Stochastics, 2026; Remark A.6 on page 28 of arXiv 2404.03783v3). The folding score is finite for every law-invariant coherent risk measure on bounded losses other than the mean. The proof rests on the known representation of such measures, which is cited and not checked in Lean.
- *Auctions with two bidders, a part* (Malik and Mishra, Journal of Economic Theory, 2021; Remark 1 on page 26 of arXiv 2009.12114v1). For two bidders the authors' conjecture is right: for any number of objects from two up, there is a preference and an auction with all four properties. Three bidders with more than two objects stay open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.40, 26 December 2026

Edition v53.40 settles eight more questions that other researchers left open in print, and a part of two others. It also gives a fuller answer to one that is already in the collection: the question of Pagano and Röell, until now solved in part, is now solved whole. Lean has checked the statement of each answer.

Correction: *When option quotes fail only the last condition* (problem 56: Gerhold and Gülüm, Mathematical Finance, 2020) had been answered before us, by Zhiyuan Liu on 21 December 2026 ([10.5281/zenodo.25472645](https://doi.org/10.5281/zenodo.25472645), Theorem 10.1 (b)). Our search had missed this paper. The page now names Liu first and says that we came to the answer later and have not checked Liu's proof. The problem keeps its number, but we no longer count it among the problems that we have solved.

Fuller answer:

- *What noise traders pay when orders are seen* (problem 157: Pagano and Röell, Journal of Finance, 1996, page 597). Lean has now checked the theorem for all symmetric laws with finite means and any number of noise traders. Until now it was checked for laws with finitely many values and sizes only.

New:

- *Prediction markets without discounting* (Ostrovsky, Econometrica, 2012, footnote 11 on page 2607, and page 2616). An equilibrium need not exist. In a market with three traders there is none on any finite list of prices that contains 0, 1/200, 1/4 and 1, and none when every price from 0 to 1 is allowed.
- *Several equilibria in a model of emerging economies* (Fostel and Geanakoplos, American Economic Review, 2008, page 1241, footnote 30). There can be other equilibria. In one economy the good country sells about 31 percent of its asset in one separating equilibrium and about 37 percent in another, at different prices. Equilibria in which both types sell the same amount are not settled.
- *Markets with dealers* (Hugonnier, Lester and Weill, Review of Economic Studies, 2020, page 1444). The steady-state equilibrium is not unique in general. In one market customers trade through dealers in one equilibrium and cannot trade at all in the other. In a second market both equilibria have trade with customers.
- *Trade at many prices* (Bond and Eraslan, Journal of Economic Theory, 2010, page 1700). A finer list of possible offers allows trade at as many different prices as one likes, in every symmetric market of their kind. Markets without this symmetry, such as the authors' numerical example, are not covered.
- *What speculators study* (Froot, Scharfstein and Stein, Journal of Finance, 1992, page 1471, and footnote 13 on page 1476). The four quantities of the model have closed forms, and the equations have exactly one positive solution for every number of speculators and every horizon above zero. The polynomial that says when noise is as good to study as the asset is a cubic, and we give its roots.
- *Gold and bubbles* (Tirole, Econometrica, 1985, page 1511). The conjecture that the results on reserve requirements hold for more general utilities is false as stated. In an economy where people must hold four fifths of their savings in gold, the interest rate can swing between two values for ever. In this example people save less when they earn more on their savings.
- *Beliefs that move without jumps* (Cardaliaguet and Rainer, Mathematics of Operations Research, 2009; pages 29 and 39 of arXiv 0810.0220v1). The informed player does not always have an optimal plan under which the belief of the other player moves only by jumps. In a game with five states and payoffs that change with time, the belief moves without a jump until the end under every optimal plan.
- *A secret number* (Acciaio, Fontana and Kardaras, Stochastic Processes and their Applications, 2016; Remark 1.13 on page 9 of arXiv 1401.7198v3). Every single value of the secret can be ruled out with a chance of at least one half when public news comes, while no set of values of positive size is ever ruled out as a whole. This closes one way to build a gain for the insider, not the gain itself.
- *Signals that leak, a part* (Haghtalab, Qiao and Yang, 2025, page 20 of arXiv 2411.16624v2). A leak inside a group is not always harder for the sender than a leak to one person. The questions on leaks to everybody and on leaks that grow stay open.
- *Clearing payments with credit default swaps, a part* (Čertík, 2026, pages 47 and 48 of arXiv 2611.00855v1). When each bank holds at most two swaps, no fast method is to be expected at the error 1/9, the lower end of the open range. Lean checks the central step of the reduction; the rest is cited or on paper. The range above 1/9 stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.39, 26 December 2026

Edition v53.39 settles three more questions that other researchers left open in print, and a part of four others. Lean has checked the statement of each answer.

- *Arbitrage capital that keeps itself alive* (Xiong, Journal of Financial Economics, 2001, page 261; Kyle and Xiong, Journal of Finance, 2001, page 1415). Both papers report the conjecture that long-term investors with a fixed demand curve guarantee an equilibrium with a stationary distribution of wealth. This is not so for all parameters, neither with one risky asset nor with two: if the convergence traders are impatient enough, no equilibrium with the properties the papers describe has a stationary distribution of positive wealth. The numbers used in the papers are not covered.
- *Stress tests with more than two grades* (Inostroza and Pavan, Theoretical Economics, 2025, page 788, footnote 29). The conjecture that pass or fail tests are enough also when the investors' signals are correlated is false: with a common shock that only the policymaker sees, three messages prevent every avoidable default, and no pass or fail test on which all investors act alike does so.
- *Prices of stored goods* (Deaton and Laroque, Journal of Political Economy, 1996, page 903). When good harvests tend to be followed by bad ones, a good harvest need not raise the price at a given amount on hand: if enough of the stock spoils each year, it can lower the price. The two states of our example do not come up in the long run, and the case in which nothing spoils stays open.
- *Conjecture 6 of Grossman and Stiglitz, a part* (American Economic Review, 1980, page 395). For traders who are alike when they trade, with no noise, a positive cost and finitely many states, nobody buys information in equilibrium, as the authors say, but an equilibrium can exist. It exists exactly when nobody would gain from the information at the price that forms without it. The other six conjectures are not touched.
- *What a continuous price can show, a part* (Breon-Drish, Online Appendix to an article in the Review of Economic Studies, 2015, page 12, footnote 5). The condition on the derivative of the price can be dropped if beliefs, best demands and cleared markets are required at every price and in every state. The conjecture as printed, where beliefs are fixed only for almost every price, stays open.
- *Orders that wait in a limit order book, a part* (Kelly and Yudovina, Mathematics of Operations Research, 2018; pages 6 and 7 of arXiv 1504.00579v4). For a book with two active prices and the same order flow on both sides, the expected number of waiting orders at each price has an exact formula. The joint law of the best bid and the best ask stays open.
- *Testing a signal that can expire, a part* (Bonacorsi, 2026, page 30 of arXiv 2610.01115v2). When the signal can die at any moment with the same chance per unit of time, the rule of the paper with one constant threshold is the best possible. Other laws of the deadline stay open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.38, 26 December 2026

Edition v53.38 settles four more questions that other researchers left open in print, and a part of a fifth. Lean has checked the statement of each answer.

- *Senders who compete to persuade* (Gentzkow and Kamenica, Review of Economic Studies, 2017, page 304, footnote 9). When the senders care about what a receiver does, a condition strictly weaker than that of the article is necessary for competition never to reveal less than collusion. We state it and prove it for any signals and finitely many states.
- *How an informed player reveals what they know* (Cardaliaguet and Rainer, Mathematics of Operations Research, 2009; page 39 of arXiv 0810.0220v1). The best way need not be unique, even with only two states: in one game two different laws of the belief are both optimal. The answer uses Proposition 4.1 of the authors.
- *Long contracts with learning* (He, Wei, Yu and Gao, Review of Financial Studies, 2017, page 2055). The volatility of the information rent is positive at every level strictly between zero and its upper limit, under the condition of the paper. The answer rests on Proposition 2 of the authors.
- *Weights for sharing risk* (Lauzier, Lin and Wang, page 13 of arXiv 2302.04034v2, 2025). A Pareto optimal way of sharing a risk need not be the best one for any weighted sum of the agents' measures, when these measures ignore sure amounts. There are three agents for whom sharing nothing is Pareto optimal, and no weights support it.
- *What noise traders pay when orders are seen, a part* (Pagano and Röell, Journal of Finance, 1996, page 597). When the insider chooses how to trade, the average trading cost of a noise trader is not higher in the transparent auction than in the dealer market, in every pair of symmetric equilibria. The proof on paper covers all laws; Lean has checked it for laws with finitely many values and sizes, and therefore we count it as a part.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.37, 26 December 2026

Edition v53.37 settles three more questions that other researchers left open in print, and a part of two others. It also gives fuller answers to two that are already in the collection: the question of Gromb and Vayanos, until now solved in part, is now solved whole. Lean has checked the statement of each answer.

Fuller answers:

- *Arbitrageurs who need collateral* (problem 136: Gromb and Vayanos, Journal of Financial Economics, 2002, page 17 of the authors' version). When the supply shock is uncertain, an equilibrium always exists, for every number of trading periods and all bounded shocks. Until now this half was proved on paper only; now it is in Lean, and the problem is no longer marked as solved in part. As said before, the equilibrium need not be unique.
- *Trading before the opening* (problem 113: Medrano and Vives, RAND Journal of Economics, 2001, page 229). With market orders uniqueness fails for some parameters with every number of rounds from three up. Until now this page showed it for three rounds only. The earlier Lean files are unchanged, and five are new.

New:

- *Refusing payments in a channel* (Bastankhah and others, 2022, page 11 of arXiv 2209.11936v1). The conjecture is true as a worst case over the fees: no deterministic rule has a better guarantee than about 2.62 times the cost of a planner who knows all payments beforehand, as soon as the fixed part of the rejection fee is small enough. For some other fees a guarantee of 2 is possible.
- *Agents with more neighbours* (Zhang and Vasconcelos, 2023, page 7 of arXiv 2309.16931v1). The authors conjectured that the expected potential increases with the number of neighbours. It does not in general: from any regular network to any regular network with one more neighbour for each agent it falls, when the choices are nearly random and when they are nearly exact. Between these it can also rise.
- *Prices that overshoot* (Roşu, Review of Financial Studies, 2009, page 4621, footnote 34). Overshooting does not hold without restrictions on how often orders of each size arrive. If orders for one unit and for two arrive equally often, there is an exact example in which the price rises a little at once and much more afterwards. If the arrival rates of all sizes are equal, no size overshoots.
- *One asset on several exchanges, a part* (Malamud and Rostek, American Economic Review, 2017, page 3335, footnote 18). The equilibrium is unique whenever no trader can trade the same asset in two exchanges. If some can, there is at most one equilibrium in which every order of a trader moves the prices. Whether there can be another one stays open.
- *Do larger groups learn faster, a part* (Rospuskova, 2026, page 19 of arXiv 2612.04712v1). If everybody sees everybody, signals are symmetric with finitely many values and there are two actions, three people learn at least as fast as two, and a group of 2n - 1 at least as fast as a group of n. Whether each added person helps stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.36, 26 December 2026

Edition v53.36 settles six more questions that other researchers left open in print, and a part of two others. They are about fast news, goods of unknown quality, the sale of advice, market makers, beliefs, and people who learn from each other. Lean has checked the statement of each answer.

- *Trading on fast news* (Foucault, Hombert and Roşu, Internet Appendix of the Journal of Finance, 2016, page 9 of the version of 25 March 2015). Each step of their equations, taken backwards from the last round, has at most one solution, for all parameter values that the model allows. We do not show that each step has one, nor that the whole equilibrium is unique for a given start.
- *Goods of unknown quality* (Moreno and Wooders, Theoretical Economics, 2016, page 617, footnote 8). The conjecture is true under the two conditions of the section in which it stands: in every equilibrium of the market that is open for ever, buyers and sellers of good quality gain nothing, and sellers of low quality gain what they would in a competitive market of one day. The second condition cannot be dropped.
- *Selling a fund and advice* (Admati and Pfleiderer, Econometrica, 1990, page 916, footnote 18). The result that a seller of information need not offer both does not extend to a seller whose own information is imperfect. In an exact example some traders buy a signal, others buy shares of a fund, and the seller earns more than from the best of either alone. It does hold when all who buy the signal also hold shares of the fund.
- *A market maker without a limit on the inventory* (Guéant, Lehalle and Fernandez-Tapia, 2013, pages 3 and 23 of arXiv 1105.3115v5). The exact quotes are not admissible in the class of the paper, since that class asks for quotes that are bounded from below. Whether they are the best quotes in a wider class stays open.
- *Asking people for a belief* (Pęski and Stewart, 2026, page 31 of arXiv 2506.12167v2, footnote 19). It can matter that the payment sees only the value of what was asked: there is a decision problem with three states and four actions, and a question, that can be asked with honest incentives only if the payment may depend on the state.
- *Informed trading when the value has a lognormal law* (Back, Cocquemas, Ekren and Lioui, 2021, page 39 of arXiv 2006.09518v3). Without the cut that the authors use, the model does not satisfy the assumptions of their Theorem 4.1, for any parameters with a risk-averse market maker. We do not say that there is no equilibrium of another form.
- *Undecided for ever, a part* (Mossel, Sly and Tamuz, Econometrica, 2015, page 12 of arXiv 1209.5527v2). In a finite connected network in which somebody observes everybody, the chance that a person is left indifferent for ever is zero, in every equilibrium in pure strategies. For other networks the question stays open.
- *Seeing all earlier decisions or only the last, a part* (Çelen and Kariv, Games and Economic Behavior, 2004, page 12 of the authors' version). In every line of three or more people the third one is right more often when all earlier decisions can be seen. The rest stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.35, 26 December 2026

Edition v53.35 gives fuller answers to two conjectures that are already in the collection, one of Medrano and Vives on trading before the opening and one of Vives on traders who hold for one period only. It also settles one more question that other researchers left open in print, on what traders pay in an auction, and a part of another, on arbitrageurs who need collateral. Lean has checked the statements named below; where a proof is on paper only, this note says so.

Fuller answers:

- *Trading before the opening* (problem 113: Medrano and Vives, RAND Journal of Economics, 2001, page 229). With market orders both halves of the conjecture fail for some parameters. Existence: for every number of rounds from two up there are parameters without any linear equilibrium. Uniqueness: with two rounds there is never more than one, and we now say exactly when there is one; with three rounds there can be at least three. Until now this page treated only the existence half with two rounds. The earlier Lean file is unchanged, and sixteen are new.
- *Traders who hold for one period only* (problem 133: Vives, Review of Financial Studies, 1995, pages 139 and 140). A second market with three linear equilibria is added. It has five periods and lies inside the range of parameters that the article simulated. As before, only equilibria in which every price moves are meant, and the case of three periods is not settled.

New:

- *What uninformed traders pay in an auction* (Pagano and Röell, Journal of Finance, 1996, page 586). The authors conjectured that an auction in which only the sum of the orders is seen cannot be cheaper for uninformed traders at every trade size than one in which every order is seen. It can. Lean checks an example with one uninformed trader and one with two; for every number of them the proof is on paper. As in the conjecture, the insider trades in the same way in both auctions.
- *Arbitrageurs who need collateral, a part* (Gromb and Vayanos, Journal of Financial Economics, 2002, page 17 of the authors' version). The authors had shown neither existence nor uniqueness of the equilibrium when the supply shock is uncertain. It need not be unique: there is a market with two equilibria, with a utility function built for the example. For the usual power utilities uniqueness is not settled. That an equilibrium always exists is proved on paper and not in Lean.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.34, 26 December 2026

Edition v53.34 settles six more questions that other researchers left open in print, first of all the uniqueness conjecture of Vives from 1995 on traders who hold for one period only. Lean has checked the statement of each answer.

- *Traders who hold for one period only* (Vives, Review of Financial Studies, 1995, pages 139 and 140). Vives conjectured from simulations that his market with short-term traders has just one linear equilibrium for any number of trading periods. It does not always: a market with four periods, and all private information at the start, has three. As in the article, only equilibria in which every price moves are meant. The case of three periods is not settled. None of the results of Vives rests on uniqueness, as he says himself.
- *Redundant information and prices at two dates* (Banerjee, Breon-Drish, Kaniel and Kremer, Journal of Economic Theory, 2023, page 23). The authors could not prove that the equation for their linear equilibrium has only one solution, and found only one in their computations. It can have more. If at least one ninth of the investors at the second date are informed, there is exactly one linear equilibrium, whatever the other parameters are. For every smaller share there are markets with at least three.
- *When all choose the same* (Gale and Kariv, Games and Economic Behavior, 2003, quoted from page 20 of the preprint). The second of two conjectures in the paper says that people in a network who all choose the same action will do so for ever. In the general model of the paper this is not so: in an example with two people both choose the same action at the first date, and both leave it at the second and never come back. The special cases of the authors stand, and their first conjecture is not touched.
- *How well an auction can do when the seller does not know what the bidders know* (Du, Econometrica, 2018, page 1582). The author asked whether a rule for sharing out the good could make one number, on which his revenue guarantee rests, grow faster than the logarithm of the number of bidders. For differentiable rules it cannot, so his own rule is best possible up to a constant factor. This is a limit to one sufficient condition in the paper and not to what other auctions can guarantee.
- *Paying debts early* (Zhou, Wang, Varsos, Bishop, Savani, Calinescu and Wooldridge, Journal of Artificial Intelligence Research, 2024, page 903). When a firm in default pays nothing and firms maximize their total assets, a stable choice of early payments need not exist: there is a network of seven firms without one. With two theorems of the authors, existence is now settled for every size of the default costs. Only choices without chance are meant.
- *Insurers who insure one another* (Klages-Mundt and Minca, Management Science, 2020, page 4251). The authors conjectured that what each insurer owes is uniquely determined if losses die out in every regime that can occur. This is true for any number of firms and contracts, with or without caps. There is also one metric in which the whole system contracts, so the liabilities can be computed by iteration at a geometric rate.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.33, 26 December 2026, 06:25:15 UTC

Edition v53.33 settles five more questions that other researchers left open in print: how much rarer contact may become before a group can fail to agree for ever, whether banks that may hand over debt claims always come to rest, whether burning money can help trade, whether a well-known model of arbitrage capital has a second solution, and how good it is to save the bank with the highest threat index first. Lean has checked the statement of each answer.

- *When listening does not lead to agreement* (Lehrer and Shaiderman, 2026, pages 14 and 15 of arXiv 2612.23907v1). If the rounds of listening grow no faster than a constant times a logarithm, a group comes to agree; the authors asked for the exact constant in the worst case. For three or more agents it is one over the product of two numbers: half of the number of other agents, rounded down, and the logarithm of one over the least weight. Below it there is always agreement, and above it there is a network without. What happens exactly at the constant stays open for an even number of agents.
- *Banks that hand over debt claims* (Kanellopoulos, Kyropoulou and Zhou, AAMAS 2023, page 267). A stable outcome need not exist, in both cases that the authors left open: when banks maximize their total assets, with no default costs or with full ones, and when they maximize their equity, with any default costs. Only choices without chance are meant.
- *Burning money in a trade between two* (Babaioff, Nisan and Shaulker, 2026, page 7 of arXiv 2611.05505v1). When the values of buyer and seller may depend on each other, no rule of the kind asked about can guarantee a constant share of the possible gains from trade, even if it may burn money. This is a worst case; for other distributions burning money may help. An unpublished manuscript of Rubinstein and Wang (2024), which we could not see, shows this without burned money and may already cover it with burned money.
- *One solution and no other* (Kondor and Vayanos, Journal of Finance, 2019, page 18 of the authors' version). The authors construct a solution of their equilibrium equation and say that this does not rule out others. There are none under their own boundary conditions, for all parameters, and the same holds when the hedgers live long. The theorem is about the equations and not about every equilibrium that the market might have.
- *Which bank to save first* (Zhou, doctoral thesis, University of Essex, 2023, page 132). A regulator who always helps the bank with the highest threat index reaches at least three quarters of the best result for small budgets; the author asked how this extends to larger ones. Three quarters does not hold for every budget too small to make all banks solvent. The greatest share that does, in all networks without default costs, is 1 - 1/e, about 0.632.

Problem 121, on richer arbitrageurs (Kondor and Vayanos, edition v53.32), has a sharper answer now. With hedgers who live long, the arbitrageurs' dynamic risk aversion falls with their wealth for every hedging demand if and only if their own risk aversion is at most the ratio of their discount rate to the interest rate. This line is our addition; the paper does not ask for it. The 27 Lean files of that problem are unchanged and 13 are new, some of them for the question on a second solution.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions in the works that we could read. The manuscript named above may hold one for the third. If you know an earlier answer, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.32, 26 December 2026, 05:59:16 UTC

Edition v53.32 settles five more questions that other researchers left open in print, first of all a conjecture of Admati and Pfleiderer from 1986 on how to sell information, and a part of three others. Lean has checked the statement of each answer.

- *Selling information* (Admati and Pfleiderer, Journal of Economic Theory, 1986, page 430). The first of their two conjectures on that page is true: no feasible way of selling the information earns more than giving each buyer a signal with their own independent noise. This holds for noises with any variances and covariances, and for any set of buyers. The second conjecture is not claimed.
- *Richer arbitrageurs* (Kondor and Vayanos, Journal of Finance, 2019, page 16 of the authors' version). When those who hedge live long, the equations of the model have a solution for all parameters, with all the limits that the paper lists. One property does not always carry over from short-lived hedgers: the arbitrageurs' dynamic risk aversion falls with their wealth if their own risk aversion is at most 1, but for some larger ones it does not. The entry does not say for which larger ones it falls.
- *A futures market with financial traders* (Goldstein and Yang, Journal of Finance, 2022, page 2627). The authors could not show for all parameters that the linear equilibrium is unique, and found only one in their trials. It is not always unique, but more than one needs an almost perfect hedge. If the correlation between the demand shock that nobody can forecast and the return on the hedgers' other investment is at most about 0.9986 in size, there is exactly one, whatever the other parameters are. For every correlation closer to 1 or -1 there are economies with at least three.
- *When two experts disagree* (Cheng and Börgers, 2026, page 25 of arXiv 2612.06946v1). For two experts with a yes or no signal each, an exact finite test tells for all accuracies which patterns of disagreement cannot be improved for every decision. This is the first of the open questions in that section.
- *A broker with one sample* (Hajiaghayi, Peng and Shin, 2026, page 19 of arXiv 2603.03016v1). A broker who sets both prices from one past value of each side does not always earn a constant share of the best profit: there are bounded and continuous distributions, the same for both sides, for which the share is as small as one likes.
- *Investors with a value-at-risk limit, a part* (Kang, doctoral thesis, MIT, 2018, page 74, in a chapter based on joint work with Kaji). The demand of the uninformed is not always unique: there is an economy with three solutions at one price. At a given price it is unique for every mean supply exactly when one explicit function is increasing. A condition written in the parameters themselves is not given.
- *Sellers of data, a part* (Ray Chaudhury, Garg, Sharma and Song, ICML 2026, page 13 of arXiv 2608.14018v1). No bound on the number of best prices depends only on the numbers of buyers and sellers. If every buyer who still has money can pay the price in full, the number is at most the number of buyers. This condition is ours.
- *Two bidders with public budgets, a part* (Eliaz and Gonen, 2026, Section 9 of arXiv 2612.35962v1). For two bidders there is an auction of the kind asked for, if every kind of auction is allowed. In one exceptional case its price reads a code of the bidder's own report, so it is not a menu mechanism, and it is Pareto optimal only against outcomes that pay no bidder. Menu mechanisms and three or more bidders stay open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.31, 26 December 2026, 05:43:42 UTC

Edition v53.31 settles four more questions that other researchers left open in print, and a part of three others: on trading before the opening, on persuasion with two go-betweens, on forecasts scored on several observations, on paying for a public project, on a measure of risk, on advisers who limit what they recommend, and on the revenue of an auction. Lean has checked the statement of each answer.

- *Trading before the opening* (Medrano and Vives, RAND Journal of Economics, 2001, page 229). The authors conjectured that their game with market orders always has exactly one linear equilibrium. It does not always have one: with two rounds, a small chance of an early opening and competitive traders who are nearly risk neutral there is none. Their own special cases stand, and whether there can be more than one is not treated. The note on what the price can learn (problem 94) now says this too; its theorem speaks of every linear equilibrium and is not touched.
- *Persuasion with two go-betweens* (Arieli, Babichenko and Sandomirskiy, 2022, page 17 of arXiv 2203.04285v2). With two mediators and two states, finitely many signals are not always enough for the best persuasion: in an example every outcome with finitely many beliefs is strictly worse for the sender. The description of the game by two sets is a theorem of the authors and is cited.
- *Forecasts scored on two observations* (Casalaina-Martin, Frongillo, Morgan and Waggoner, COLT 2017, page 5). The authors asked whether a property that several independent observations bring out always extends to observations that depend on each other. It need not: for a property of three outcomes no extension with one report exists, in the sense of their Definition 5. With two reports there is one.
- *Paying for a public project* (Guo, 2026, page 14 of arXiv 2610.10995v1). The author did not know whether either of two error bounds is tight. The bound of Lemma 4.2 is tight up to a constant factor. The bound of Lemma 4.6 is not: it grows only with the square of the number of rounds and not exponentially.
- *A measure of risk, a part* (Finocchiaro, Frongillo and Waggoner, NeurIPS 2021, page 9). The authors conjectured that a convex loss for conditional value at risk needs at least three dimensions. For distributions with a finite mean on a common interval that is bounded below, two are enough. For the whole real line the conjecture stays undecided.
- *Advisers who limit what they recommend, a part* (Wang, 2026, pages 29, 33 and 34 of arXiv 2610.33390v4). In the two-state model the best limit of the kind studied is, up to memory four, the largest one that can still be enforced. At memory five no single ranking of the limits holds for all discount factors, and from there on the question stays open.
- *The lowest revenue of a first-price auction, a part* (Zhang, 2026, pages 25 and 30 of arXiv 2610.24901v1). With two buyers and uniform values no equilibrium reaches the lower bound on revenue. For one explicit prior the bound is still the exact guarantee, as an infimum. For which priors it is exact stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.30, 26 December 2026, 05:31:18 UTC

Edition v53.30 settles five more questions that other researchers left open in print, and a part of two others: on outcomes that need infinitely many cases, on three traders who learn from the price, on people who are not certain of their own opinions, on payment networks, on measures of risk, on fire sales, and on sellers who build up trust and use it up. Lean has checked the statement of each answer.

- *Three traders who learn from the price* (Du and Zhu, Journal of Economic Theory, 2017, page 296). The authors left open whether three traders whose values depend on each other can have equilibria other than the linear one. Among smooth equilibria that stay best when all signals are known there are none, at prices that clear the market. If the own signal has a weight of at most two thirds, there is no equilibrium of this kind at all.
- *People who are not certain of their own opinions* (Yang and Brandenburger, 2026, page 11 of arXiv 2605.30017v2). Two people who are certain of each other's opinions, and so on without end, must agree, and a true fact of which both are certain in this way is common knowledge. The condition that people are certain of their own opinions is not needed. This is for finite spaces, with the other conditions kept.
- *Outcomes that need infinitely many cases* (FayazBakhsh and Fazli, 2026, page 12 of arXiv 2611.20110v1). When people see only some of the others, a reasonable outcome cannot always be justified by finitely many cases, even if the players may hold beliefs with chances. A game of six players with two actions each shows this.
- *Payment networks* (Goel and Ramseyer, 2020, Conjecture 5.1 of arXiv 2004.06167v3). More room in one channel of a network of credit does not always help: on a network of eight nodes, raising the capacity of one channel lowers the chance that a certain payment goes through. The two cases in which the authors prove that more capacity does no harm stand.
- *Measures of risk* (Assa, 2026, question (1) on page 18 of arXiv 2612.33680v1). The least number of probability models behind a certain measure of risk can drop by any amount when the level rises a little, if there are enough states. This is the first of three open questions in the paper; the other two are not treated.
- *Whether a fire sale comes to rest, a part* (Bertschinger and others, 2023, page 19 of arXiv 2206.14429v3). To decide whether such a game has an equilibrium without chance is NP-hard, for prices that react in a concave way and already for one fixed value of the price parameter. The exact complexity class stays open. Lean checks the step from a known hard problem to the game; that this problem is hard is cited.
- *Trust that is built up and used up, a part* (Arcaklioglu and Eksin, 2026, page 24 of arXiv 2610.40881v1). The authors expected that a seller goes through cycles of honesty and deception once each change costs enough. In their approximate formula for the payoff it is the other way round: a high cost makes every cycle worse than never changing, and with a low cost some cycle is better. The actual trust process, which the formula only approximates, is not covered.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.29, 26 December 2026, 05:23:06 UTC

Edition v53.29 settles eight more questions that other researchers left open in print, and a part of two others: on trading costs that keep a market calm, on the price before the opening, on screening by refusals at random, on how trades move a price, on a reserve behind bets on rare events, on an adviser who limits how often to say yes, on the order in which experts vote, on the talk that serves a listener best, on the cost of information, and on market makers who quote at random. Lean has checked the statement of each answer.

- *Trading costs that keep a market calm* (Cordoni and Lillo, equation (14) on page 30 of arXiv 2004.03546v4). The formula that the authors conjectured is right: the largest trading cost that is ever needed is a quarter of the largest eigenvalue of the cross-impact matrix times the number of traders less one. It also follows from two published results taken together. The way from the game to the equations is the authors' and is not in Lean.
- *The price before the opening* (Medrano and Vives, 2001, page 243). As the authors expected from simulations, a longer trial phase before the opening does not bring the price to the true value once an informed trader who acts strategically takes part: however many rounds there are, the price learns only a limited amount. This holds in every linear equilibrium with market orders. The bound does not say whether there is one. The same bound holds when traders submit demand schedules, which the authors state without proof. Lean starts from the authors' equations for an equilibrium.
- *Screening by refusals at random* (Lovén and Tarkoma, 2026, page 23 of arXiv 2605.07671v4). When the wish to be approved outweighs the cost of exaggerating, the rule of the paper, which keeps out nearly all bad projects, is never the best: in every case of this kind some rule that lets a few of them pass gives more. Which rule is best stays open.
- *How trades move a price* (Çetin and Lin, 2026, page 20 of arXiv 2607.04221v1). The exponent that says how the price reacts to larger orders is fixed: the authors' equations for it never have more than one solution, and they have exactly one whenever two or more informed traders are possible. The authors wrote that this is not established in full generality, and assumed it; they did not call it an open question. Whether the market has only one equilibrium is another question and is not covered.
- *A reserve behind bets on rare events* (Li, Chaliasos and Xu, 2026, page 9 of arXiv 2611.41626v1). One reserve can back claims on many independent markets, and the authors showed that the claims can grow like the square root of the number of markets. They cannot grow faster, however they are spread. This is for markets with the same chance, with the chance and the allowed risk levels fixed. The formula for the reserve is taken from the paper.
- *An adviser who limits how often to say yes* (Wang, 2026, pages 29 and 34 of arXiv 2610.33390v4). Limits that look back over a finite record cannot always bring the adviser as near as one likes to the best possible result. In one example every such rule, however long its record, stays at least one fortieth of a unit below the limit of four ninths. Which rule is best stays open.
- *The order in which experts vote* (Alpern and Chen, 2021, Conjecture 1 of arXiv 2006.14045v2). With five voters another order can give a slightly higher chance of a right majority than the order that the authors propose. The gain in our example is about 0.000014. For three voters the authors' order is the best, as they proved. We have read the arXiv version, not the text of the journal.
- *The talk that serves a listener best* (Babichenko, Talgam-Cohen, Xu and Zabarnyi, 2024, page 28 of arXiv 2311.09011v2). No fast method finds an equilibrium of cheap talk in which the listener gets within 1/7620 of the most that is possible, unless P equals NP. Lean checks the step from a known hard problem to the game. That this problem is hard is cited.
- *The cost of information, a part* (Bloedel, Denti and Pomatto, 2026, page 7 of arXiv 2510.03482v2). The authors asked how two classes of information costs are related. Neither contains the other, also among continuous costs, and the two share more than the family known before. One direction follows already from an example of the authors. Which costs lie in both stays open.
- *Market makers who quote at random, a part* (Onger and Foscari, 2026, page 11 of arXiv 2610.30891v1). If only one middle price fits the values of the asset, equilibria in which market makers quote at random or follow a common signal bring nothing new: the best quotes are almost surely those of the equilibrium without chance, for any number of makers. If several middle prices fit, the question stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.28, 26 December 2026, 05:14:40 UTC

Edition v53.28 settles two more questions that other researchers left open in print, and a part of eight others: on following the majority, on training forecasts, on persuasion, on forecasts and those who give them, on things for whoever will wait, on bets, on joint beliefs, and on public debt. Lean has checked the statement of each answer. What stays open is said for each.

- *Following the majority* (Amir, Baldasso and Beilin, 2023, Conjecture 3.8 of arXiv 1911.08613v2). When people follow the majority around them, a further point of early support can bring less at the end than the point before it. One network of 488 people shows this, so the conjecture is false.
- *Training forecasts* (Shah, Cardone and Dytso, 2026, Conjecture 1 of arXiv 2603.02533v1). With three outcomes, the best forecast under the focal loss always gives the rarest outcome more than its true chance, unless all three are equally likely. With four or more outcomes it can be less, as the authors had shown.
- *Persuading somebody bit by bit, a part* (Che, Kim and Mierendorff, 2023, page 28 of arXiv 2003.07338v5). There are equilibria whose pair of payoffs lies outside the set that Corollary 1 of the paper gives, so these pairs are not all. The ranges of Theorem 2 for each side alone are not refuted and stay open.
- *The smallest range for a forecast, a part* (Frongillo and Kash, 2021, page 18 of arXiv 1506.07212v3). If one may ask only for averages, no finite number of them settles the smallest range that holds a given share of the cases. For the three wider kinds of figures in the paper the question stays open.
- *Honest contests of forecasters, a part* (Frongillo, Gomez, Thilagar and Waggoner, 2021, page 17 of arXiv 2102.08358v2). A knockout contest is exactly truthful and needs a number of events of order n for n forecasters, below the order n log n known before. Because of the constants it needs fewer events only for extremely large n. Whether the order log n can be reached stays open.
- *Experts who agree on what to say, a part* (Neyman and Roughgarden, 2022, Question 5.2 of arXiv 2109.01308v2). Three experts can be paid for honest forecasts so that no group of them gains by an agreement: pay each for their own score minus the score of the next one in a circle. For four or more experts the question stays open.
- *A thing for whoever will wait, a part* (Ganesh and Hartline, 2025, page 52:20). For one thing to give away, the loss known for the case in which all come at once can be matched when people come one by one, if the order is chosen or known when the prices are set. Other orders, and several things, stay open.
- *Bets against random order, a part* (Vovk, 2024, page 9 of arXiv 2402.03035v1). If the ranking of the data may be chosen together with the bets, there need not be one best way for every step. How to choose the pair for a fixed number of observations stays open.
- *Investing by a joint belief, a part* (Chambers, Echenique and Hayashi, 2024, pages 18 and 19 of arXiv 2405.01655v1). For investors with logarithmic utility there is a rule that nobody gains from misleading, that treats all alike, follows a unanimous group and can reach every belief. For other utility functions the question stays open.
- *Public debt and inflation, a part* (Piergallini, 2026, page 6 of arXiv 2610.32963v1). The results do not extend in general to prices that change at random times: in one economy no path except the steady state itself leads to the target. The example has a high target and rare price changes. The usual values stay open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.27, 26 December 2026, 05:04:57 UTC

Edition v53.27 settles seven more questions that other researchers left open in print, and a part of two others: on what a seller of information can earn with fixed prices, on honest rules for three bidders, on forecasts that are scored together, on what a group expects, on learning from others, on fair bets against a family of models, on slowed learning, on fire sales, and on budgets that add up. Lean has checked the statement of each answer.

- *Fixed prices for information* (Zhang, Liu and Wang, 2026, pages 3, 12 and 14 of arXiv 2610.34369v1). Somebody who sells reports on several offers at prices that are fixed before the search begins can always earn more than one third of what the information is worth to the buyer: at least 1003/3000 of it, however many offers there are. The authors had shown one third and asked whether more is always possible. This is for offers that do not depend on each other and are each worth either a high or a low amount. The best share is not known.
- *Honest rules for three bidders* (Loiseau, Mauras and Xu, 2026, page 27 of arXiv 2603.18668v1). To find the best one is NP-hard already for three bidders, in the general model of the paper, in which a value need not rise with the information. If values must rise with it, the question stays open.
- *Forecasts scored together* (Frongillo and Kash, 2015, Conjecture 14). Two figures can be scored together although one of them is no ratio of averages in any form. That such ratios can be scored together is the authors' own result.
- *What a group expects* (Golub and Morris, 2020, page 37 of arXiv 2009.13802v1). The bound of the authors, with the same simple ratio, also holds when some signals never occur and not everybody is linked to everybody. The authors expected that a higher power would be needed. The constant depends on the smallest link of the network.
- *Learning from others* (Dasaratha and He, 2026, page 14 of arXiv 1911.10116v11). Whoever watches whom, in the long run somebody gains at most 2 - 1/K signals per generation, where K is the size of a generation. The bound is reached when everybody watches everybody. Lean starts from the authors' formula for the best action.
- *Fair bets against a family of models* (Zhang, Ramdas and Wang, 2024, page 28 of arXiv 2305.16539v4). Without a condition the conjecture is false: a bet can grow without limit against a mixture of the models for which it is fair. If the family contains all its mixtures, the conjecture is right. The authors had said that conditions may be needed; the weakest one is not found.
- *Slowed learning* (Jin, 2026, page S13 of the supplement to arXiv 2610.11615v1). If learning is slowed by a fixed power, no story ever wins for good. With a power that falls at a suitable rate one can, as an example shows.
- *Fire sales, a part* (Bertschinger and others, 2023, page 19 of arXiv 2206.14429v3). If funds may sell their assets in unequal parts, an equilibrium need not exist: we give two funds and two assets for which no pair of fixed plans is stable. Which cases have an equilibrium, and how to compute it, stays open.
- *When budgets add up, a part* (Devanur, Dudík, Huang and Pennock, 2015, page 8 of arXiv 1510.02045v1). The authors' condition on angles is necessary for the quadratic market maker, with any finite set of outcomes in any dimension. For other market makers the conjecture stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.26, 26 December 2026, 04:55:49 UTC

Edition v53.26 settles six more questions that other researchers left open in print: on markets with costly information, on buyers who may reveal what they know, on ascending auctions, on fast and reliable news, on auctions with a second market, and on a standard bet against a claim. Lean has checked the statement of each answer.

- *Costly information* (Rahi and Zigrand, 2018, page 572). In their symmetric model an equilibrium exists exactly if two explicit inequalities in the correlation and the costs of information hold for some number of types. Lean starts from the authors' own conditions for an equilibrium.
- *Buyers who may reveal what they know* (Halpern, Kehne and Tucker-Foltz, 2022, Conjecture 3.3 of arXiv 2106.13882v2). If both reveal in the same way in which interval their value lies, no way of doing so is better for them than revealing nothing. Lean covers finitely many intervals and starts from a formula for the gain that is derived on paper.
- *Ascending auctions* (Ausubel and Schwartz, 1999, pages 15 and 16). In the game in which bidders may raise their demand again, three bidders can have two equilibria with different bids and different gains. The extension of the rules to three bidders is ours. The other game of the paper stays open for small price steps.
- *Fast and reliable news* (Koh and Li, 2026, page 25 of arXiv 2610.25814v1). In one example, news with three possible signals is both faster and more often right in the end than any news that only ever reveals a bad product.
- *Auctions with a second market* (Babaioff, Immorlica, Li and Lucier, 2022, page 30 of arXiv 2107.05853v2). With two buyers whose values follow the same law, the good always ends up with the one who values it more. The condition that bids rise with the value is not needed.
- *A standard bet against a claim* (Ramdas, Ruf, Larsson and Koolen, 2022, page 30 of arXiv 2009.03167v3). The standard bet against the claim that errors are small cannot be improved, when each new observation, given those before it, takes no single value with positive probability. This is how we read the authors' word nonatomic for a whole sequence; other readings are not treated.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.25, 26 December 2026, 04:49:14 UTC

Edition v53.25 settles four more questions that other researchers left open in print, and a part of two others: on when large traders keep trading, on fat tails, on the loss from coarse prices, on the choice between experts, and on payment for honest answers. What Lean checks is said for each.

- *When large traders keep trading* (Kyle, Obizhaeva and Wang, 2018, Conjecture 1, page 625). Traders who differ only in how far they trust their own news keep trading exactly when each trusts it enough, by the condition of the paper.
- *The same with private reasons to hold* (Conjecture 2, page C-14 of their appendix). Trade lasts exactly when the private reasons are strong enough. This is for value functions of the form that the authors assume and with the budget rule of their main model.
- For both conjectures: Lean checks that the paper's equations have a solution of the needed kind exactly under the stated condition, and that at such a solution no other plan does better. For the second step it takes as given the paper's filtering and Bellman equation and standard facts of stochastic calculus about the model's own processes (Girsanov's theorem and linear stochastic equations); these, and that the paper's plan keeps the budget rule, are proved or cited on paper.
- *Fat tails* (Çetin and Waelbroeck, 2023, condition (7.33)). As a general condition for an equilibrium it is false: for every tail index above one there is a fat-tailed value for which a market with a single informed trader has an equilibrium. For the Student and Pareto laws, and for more than one insider, the question stays open.
- *The loss from coarse prices* (Jin and Li, 2026, page 23 of arXiv 2611.29933v1). The exact constant follows from a short recursion for every number of prices. With three prices it is 1 + 1/(e(e - 1)), about 1.2141. The authors' reduction to a problem about curves is not in Lean.
- *A choice between experts, a part* (Komiyama, Mehta and Mortazavi, 2025, pages 2 and 3 of arXiv 2502.11483v1). For two experts a truthful rule has a regret of order sqrt(T) log T, less than the authors believed possible. Three or more experts stay open.
- *Payment for honest answers, a part* (Cvitanić, Prelec, Radas and Šikić, 2026, page 19 of arXiv 2611.38434v1). Payments by information gain cannot be implemented for all beliefs. This answers the second of two questions. The first stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.24, 26 December 2026, 04:38:00 UTC

Edition v53.24 settles six more questions that other researchers left open in print: on the price of information, on borrowing among banks, on news that helps everybody, on games with ordered equilibria, on option prices, and on tests of facts. Lean has checked the statement of each answer.

- *The price of information* (Pomatto, Strack and Tamuz, 2023, online appendix, Section A). Three rules about the price of information already fix its form. The fourth, continuity, can be left out for all studies of their main theorem. For bounded studies the matter was settled before, by Bordoli and Iijima.
- *Borrowing among banks* (Bichuch and Feinstein, 2022, page 16 of arXiv 2005.05364v3). The conjecture is right for banks that could cover their needs by selling everything. If banks may fail, it holds only if what they leave unpaid counts as borrowed. A rate of zero is not in Lean.
- *News that helps everybody* (Sato and Shimizu, 2026, page 14 of arXiv 2503.05015v4). One source of information can be better for everybody in every situation while the condition of the authors fails. So the condition is sufficient but not necessary. We give no condition that is both.
- *Ordered equilibria* (Neary, 2026, page 8 of arXiv 2611.24614v1). With two actions per player, two ordered equilibria always have a common starting point. With three players and three actions each this can fail.
- *Option prices* (Gerhold and Gülüm, 2020, Conjecture 5.4, second sentence). Prices that fail only the last condition can allow an arbitrage that works in every model at once, which is more than the authors expected.
- *Tests of facts* (Soloviev and Halpern, 2022, Section 6). Also for people who must guess, no question needs more tests than whether an odd number of facts hold. The wording of the adapted theorem is ours.

Problem 20, on sellers whom nobody can hold to their own rules, has a second example, also checked by Lean: such a seller can earn less when neither side may end with a loss (at most 65/16 instead of 33/8). It still counts as solved in part, since the case in which only the seller is protected is not answered.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.23, 26 December 2026, 04:19:59 UTC

Edition v53.23 settles six more questions that other researchers left open in print: on opinions that never settle, on a broker's prices, on endless games, on debts among banks, on honest auctions, and on traders who judge well and still lose. Lean has checked the statement of each answer.

- *Opinions that never settle* (Proskurnikov and Zabarianska, 2026, page 12 of arXiv 2611.21656v1). Two degrees of openness to the views of others are enough to keep opinions moving for ever: 14 people can go round. The known example had three degrees.
- *A broker's prices* (Hajiaghayi, Hajiaghayi, Peng and Shin, 2025, page 26 of arXiv 2410.17444v2). A broker who sets the most profitable prices can leave as small a share of the gains from trade as one likes, even if the values follow a law that is called regular. Under the stronger condition of the authors their fixed share stands.
- *An endless game without a best plan* (Sandomirskiy, 2016, page 18 of arXiv 1509.01727v2). The better informed player need not have an optimal strategy: in our game there is a better plan for every plan. Whether the other player always has one is not answered.
- *Debts among banks* (Hoefer and Wilhelmi, 2022, page 12 of arXiv 2205.15628v1). There is always a stable outcome in which every bank splits its debts into only two classes.
- *Honest auctions* (Kojima and Yamashita, 2017, page 1424). The waste per trader can shrink like the cube root of the size of the market, up to a logarithm, and not only like the sixth root. We do not claim that this rate is the best.
- *Traders who judge well and lose* (Beker and Chattopadhyay, 2010, page 2149). As the authors believed, a trader can lose nearly everything in the long run although both traders believe the truth and trade comes ever closer to perfect sharing of risk.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.22, 26 December 2026, 04:08:11 UTC

Edition v53.22 settles seven more questions that other researchers left open in print: on informed investors who hide their orders, on which questions need the most tests, on forecasters in doubt, on two games with a better informed player, on spreading heavy losses, and on matching orders by yes or no questions. Lean has checked the statement of each answer.

- *Investors who hide their orders* (Yang and Zhu, Review of Financial Studies, 2020, pages 1506 and 1507). When others trade on what they see of the orders of an informed investor, the investor may hide them behind added noise. The authors always found either an equilibrium with hiding or one without, never both, and could not prove it. It is so: one inequality of theirs decides which of the two occurs, and except where it is an equality there is exactly one linear equilibrium. This is for one informed investor, as in that section of the paper. Lean starts from the equations by which the paper defines the two kinds.
- *Which questions need the most tests* (Soloviev and Halpern, 2022). The conjecture is right if every test tells something: only the question whether an odd number of facts hold, and its opposite, need the greatest number of noisy tests.
- *Forecasters in doubt* (Christensen, Baumgartner, Hannemose, Dahl and Dahl, 2026, Conjecture 1 in arXiv 2609.39591v2). As printed, the conjecture is false: with at least two more classes than forecasts, other groups do equally well. It stays open for fewer classes, and the boundary drawn in the paper is not refuted.
- *A bounded profit from knowing more* (Sandomirskiy, 2016, page 18 of arXiv 1509.01727v2). There is a game in which the better informed player can win only a bounded amount, although the other side needs endlessly many ways of playing.
- *A profit that grows slowly* (Sandomirskiy, 2016, the same page). There is a game in which the total profit from knowing more grows without end, but only like the logarithm of the number of rounds.
- *Spreading heavy losses* (Chen, Embrechts and Wang, 2024, page 12 of arXiv 2208.08471v4). More even shares are not always riskier than less even ones for losses of the kind that they call super-Pareto. For Pareto losses themselves they are, and the authors' theorem on one loss against several stands.
- *Matching orders by yes or no questions* (Garg and Sarswat, 2025, page 25:18). To find the largest matching an exchange needs a number of questions of order n log n, as many as for sorting. For finding only the largest volume the gap stays open.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- For the two games, the step from the bound to the value of the game rests on theorems of Kuhn and von Neumann and is not in Lean.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.21, 26 December 2026, 03:49:45 UTC

Edition v53.21 settles three more questions that other researchers left open in print, and a part of each of three others. Lean has checked the statement of each answer.

Solved whole:

- *Large sellers who react to the price* (Luo and Schied, Remark 2.5 on page 5 of arXiv 1807.03813v2). For traders who shun risk, plans that react to the price add no other equilibrium to the known one in fixed plans.
- *Two people who learn from each other* (Di Tillio, Lehrer and Samet, 2022, page 596). The conjecture is false: one person can go on halving an estimate for ever, but two who start from the same belief and hear each other cannot. The authors' theorem for beliefs that stay away from 0 and 1 stands.
- *Trades in a prediction market* (Dudík, Lahaie, Rogers and Wortman Vaughan, page 37 of arXiv 1702.07810v2). If no security has a sure payoff, the number of trades needed grows at least like one over the liquidity number, as conjectured. With two sure securities it can fail.

Solved in part:

- *Where learners come to rest* (D'Andrea, Gensbittel and Renault, 2026, page 23 of arXiv 2407.06676v2, item 1). Players can settle at a point where one of them could change at no cost. Which resting points are possible in all stays open.
- *Three advisers* (Jia, Wang and Xu, 2026, page 21 of arXiv 2611.02845v1). If success is rare, three advisers who cannot work together lose at least one percent more than the square that was thought possible. The exact loss stays open.
- *The spread of opinions* (Arieli and Babichenko, 2022, page 14 of arXiv 2202.01846v1). The greatest spread is now known for three people in every case, and for a larger odd number of people unless nearly all think alike beforehand.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- For prediction markets, the theorem takes it as given that a least value and best trades exist, and the example with sure securities is on paper only.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.20, 26 December 2026, 03:35:22 UTC

Edition v53.20 settles six more questions that other researchers left open in print: on the best list of offers for a market maker, on bets that need not be tried, on how long people go on doing the same, on the worth of informed fund managers, on learning from the crowd, and on games that go in circles. Lean has checked the statement of each answer.

- *A list of offers* (Curry, Fan and Parkes, 2024, page 16 of arXiv 2402.09129v1). Their list of seven offers for a market maker in two goods is not the best: an eighth offer, one unit of one good at a fixed price, earns strictly more. Which list is the best stays open.
- *Bets that need not be tried* (Tepelyan and Lam, 2026, page 6 of arXiv 2604.24723v2). The conjecture is right: a bet that another one beats both in average gain and in gain for its risk is never the best one to add next.
- *How long people do the same* (Huang, 2026, page 16 of arXiv 2208.14570v3). The known bound for the average time between two changes of what people do can always be made smaller, as the simulations of the author suggest. The new bound is not the least one either.
- *Informed fund managers* (Malamud and Petrov, 2014, page 13 of the working paper). The number that they found negative in all their computations always is: the more managers are well informed, the less it is worth to become one of them. This is for one contract that is the same for all.
- *Learning from the crowd* (Arieli, Babichenko and Mueller-Frank, 2021 and 2024). As printed in both versions, the conjecture is false: people who trust the crowd more and then act less firmly also find the truth, and they behave differently from the known rule.
- *Games that go in circles* (Golden, 2026, page 22 of arXiv 2607.23360v1). The conjecture is false: three actions for one player are enough for circles of any length, if the other player has enough actions.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.19, 26 December 2026, 03:26:01 UTC

Edition v53.19 settles six more questions that other researchers left open in print: on how many messages a hired agent needs, on when players settle, on what an auction of places brings in, on the order of trades, on fees at automatic exchanges, and on the cost of learning. Lean has checked the statement of each answer.

- *Messages for a hired agent* (Castiglioni and Chen, 2024, arXiv 2407.05459v1). Whoever decides both what an agent is told and how the agent is paid never needs more different messages than there are states of the world, and sometimes needs that many.
- *When players settle* (D'Andrea, Gensbittel and Renault, 2026, page 23 of arXiv 2407.06676v2). If players gain only by all doing the same, the average time until they agree for good is finite. Games in which they also gain otherwise are not covered.
- *An auction of places* (Gafni and Yaish, 2024, page 12 of arXiv 2210.07793v5). The conjecture is right: if each winner pays their own bid and there are fewer places than bidders, the seller gets at least a known share of what the places are worth to the winners. Values are spread evenly.
- *The order of trades* (Ferreira and Parkes, 2023, page 6 of arXiv 2209.15569v2). Whatever fixed rule orders the trades on an automatic exchange, whoever builds the block can gain without risk as soon as there are trades of two users. Rules that use chance are not covered.
- *Fees at automatic exchanges* (Bichuch and Feinstein, 2025, page 30 of arXiv 2210.01227v4). The conjecture is wrong for exchanges of the kind they study: as the price moves away, the loss of those who lend can turn into a gain a second time. For the most common rule, the constant product, the authors show that their conjecture holds.
- *The cost of learning* (Bloedel and Zhong, 2025, pages 36 and 37 of arXiv 2511.05466v1). They conjectured that there are other costs with two natural properties besides the one they knew. For the kind of cost that their theorem treats there is none, up to the unit.

A correction: edition v53.18 said that the question of Tucker-Foltz and Zeckhauser on sellers whom nobody can hold to their rules (Problem 20) was settled as a whole. That was too much. Our theorem covers the reading in which the buyer is protected from a loss. The words of the footnote point to the seller, or to both sides, and for these readings Lean has no answer yet. The problem now stands among those that are solved in part, and its page names the readings. The theorem and the Lean file are the same.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.18, 26 December 2026, 03:10:38 UTC

Edition v53.18 settles six more questions that other researchers left open in print: on safe public debt, on prices that move less than beliefs, on the price of data, on what buyers reveal, on contracts for a search, and on sellers whom nobody can hold to their own rules. Lean has checked the statement of each answer.

- *Safe public debt* (Hirano and Toda, 2026, page 36 of arXiv 2508.16002v3). They showed two results without uncertainty and asked to extend both. With uncertainty, land priced above its rents no longer shows that a state can roll over safe debt for ever. It stays true that no generation can gain without harm to another.
- *Prices that move less than beliefs* (Kyle, Obizhaeva and Wang, 2018, Section 4.3). The conjecture is right for the two kinds of equilibrium that the page names: the price follows the traders' average estimate of growth, but always by less than the full amount.
- *The price of data* (Ray Chaudhury, Garg, Sharma and Song, 2026, page 11 of arXiv 2609.36589v1). The conjecture is wrong: one price per unit can earn as small a share as you like of what a rising price earns. The number of buyers grows as the share falls.
- *What buyers reveal* (Halpern, Kehne and Tucker-Foltz, 2022, page 16 of arXiv 2106.13882v2). A buyer who leaves to chance what to reveal can gain more than in any equilibrium without chance. This is one example with three values.
- *Contracts for a search* (Hoefer, Schecker and Schewior, 2025, page 5 of arXiv 2403.02317v3). In every case of their model some best contract never pays more for a find than the find is worth to the one who pays.
- *Sellers whom nobody can hold to their rules* (Tucker-Foltz and Zeckhauser, 2026, page 10 of arXiv 2606.01250v1). If the buyer may also walk away from any loss, such a seller can earn less than one who is bound: in our example at most 11/6 instead of 2.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened.
- For prices that move less than beliefs, the step from the market to its equations is taken from the paper and is not in Lean.
- Our searches found no earlier answer to any of the questions. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.17, 26 December 2026, 02:58:01 UTC

Edition v53.17 settles six more questions that other researchers left open in print, two of them on markets of a few large traders, and one each on the errors of a crowd, on talk before a sale, on votes that are handed on, and on bans on short sales. Lean has checked the statement of each answer.

- *Large traders who are alike* (Kyle, 1989, page 329). The conjecture is right: in a linear equilibrium, large traders who know equally much and fear risk equally all use the same rule, even if each may have a rule of its own.
- *When the other orders react to the price* (Kyle, 1989, the same page). There is exactly one symmetric linear equilibrium, however little the other orders react. The one exception is a market with no informed trader and two or more uninformed ones who do not mind risk: there is none.
- *The errors of a crowd* (Peres, Rácz, Sly and Stuhl, 2020, page 2811). The conjecture is right, and the constant is found: with the best plan of letting some people act on what they know themselves, the number of wrong choices grows like a fixed multiple of the logarithm of the number of people.
- *Talk before a sale* (Tucker-Foltz and Zeckhauser, 2026, page 22 of arXiv 2606.01250v1). A remark by the buyer that binds nobody can raise what a seller expects to earn by a factor of 2, and by any other factor.
- *Votes that are handed on* (Bloembergen, Grossi and Lackner, 2019). In every delegation game of their model there is a state in which nobody gains by changing alone.
- *Bans on short sales* (Pulido, 2014, page 21 of arXiv 1012.3102v6). The answer is no: under a ban a claim can have a highest value that no fair price measure gives. The claim has no upper bound; for bounded claims Pulido's own theorem says yes.

What is not shown, and what could not be seen:

- The page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened. For both questions of Kyle, one step is taken from the paper and is not in Lean: that the best amount in each case is also best among all rules.
- The best plan for a crowd is found only up to terms that are small beside the logarithm, and it needs to know how many people will choose.
- Two searches for each question found no earlier answer. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.16, 26 December 2026, 02:42:36 UTC

Edition v53.16 proves a conjecture that Tanaka, Skoglund and Ugrinovskii stated in 2017 on the least information that it takes to follow a moving value, and Lean has checked the whole of it.

- *The question* (IEEE Conference on Decision and Control, 2017, Conjecture 1; read in arXiv 1709.03026v1, page 5). Several values move together by normal chance in continuous time, and somebody watches them so as to stay within a given mean squared error. Can a clever way of watching, which changes with what the values have done, need less information in the long run than the best linear sensor with steady noise?
- *The answer.* No. The two rates are equal for every error that is allowed, as the authors conjectured. This holds for unstable values too, and if chance reaches some directions only through others.
- *What it means for prices.* A price can follow a value only as well as information about the value comes in. In this setting a simple rule of measurement already gives the least information that a given error costs. The model has no traders in it.
- *What Lean covers.* The theorem `TSU.conjecture1`, in 39 files that build on each other, with nothing assumed beyond the setting. Lean also checks the formula for the least rate, Theorem 2 of the paper, and that its least value is reached.

What is not shown, and what could not be seen:

- The paper does not say what the record is at the start. We take it that it knows nothing of later chance.
- The same statement in discrete time was proved by Tanaka, Kim, Parrilo and Mitter (2017), and the page names this and other work on which the subject rests.
- Our searches found no earlier proof. Two theses and the journal versions of two later papers were closed to us. If you know an earlier proof, please tell us.
- The proof was found, written and read by AI systems. No human referee has seen it.

The folder `proofs/open-problems-solved/tanaka-conjecture/` holds the proof in words, the Lean files and how to run them. `make verify-open-problems` now also runs projects of several files.

## v53.15, 26 December 2026, 02:14:47 UTC

Edition v53.15 settles five more questions that other researchers left open in print, on fire sales, on betting, on automatic market makers, on large sellers and on limited attention, and Lean has checked the statement of each answer.

- *Fire sales* (Bertschinger, Hoefer, Krogmann, Lenzner, Schuldenzucker and Wilhelmi, 2023, page 9 of arXiv 2206.14429v3). The conjecture is right in both forms that they name: two funds that answer each other step by step after a fire sale can climb towards a state in which both would rather keep everything, and never get past it. For the second form one value of the shortfall, one half, is shown.
- *How often to adjust a bet* (Hsieh, Barmish and Gubner, 2018, Conjecture 1). The conjecture is right: if the rounds are alike and independent and trading is free, waiting one round longer between adjustments never raises the best growth per round. Their Conjecture 2 is not treated.
- *Automatic market makers* (Frongillo, Papireddygari and Waggoner, 2023, page 7 of arXiv 2302.00196v2). The conjecture is right: for every number of assets from two on there is a market maker with a continuous, quasiconcave potential that no change of scale makes concave.
- *Large sellers who buy back* (Deep and Rachev, 2026, Question 4.3). The answer is yes: if the effect of a trade on the price fades slowly at first, no cost of trading rules out that sellers buy back on some calendar of trading dates. It holds for any number of sellers from two on. That the vector in the theorem describes the equilibrium is taken from the papers and is not in Lean.
- *The best use of limited attention* (Tanaka, Zinage, Ugrinovskii and Skoglund, 2022, page 11 of arXiv 2202.02880). They asked for a proof that a common relaxation is always exact, or a counterexample. There is a counterexample with two values. The step from watching to matrices is their Theorem 5 and is not in Lean.

What is not shown, and what could not be seen:

- The new page *Open problems solved* says for each problem what Lean covers, what was known before and by whom, and which works could not be opened. For market makers, three older works on preferences were closed to us, so an earlier example there cannot be excluded. The older literature on holding periods in betting is large, and only a part of it was looked at.
- Two searches for each question found no earlier answer. If you know one, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

Each problem has its folder in `proofs/open-problems-solved/`, with the proof in words, the Lean file and how to run it.

## v53.14, 26 December 2026, 01:30:46 UTC

Edition v53.14 answers two questions that other researchers called open in print, one of Emir Kamenica and Xiao Lin and one of Elliot Lipnowski and Doron Ravid, and Lean has checked the whole statement of each answer.

*Kamenica and Lin: mixing the grades.* If somebody who grades gains by binding themselves to how often each grade is given, then they gain still more by mixing, so that equal cases can get different grades. This holds whatever the grader wants, for almost all payoffs of those who read the grades.

- Where it was asked: *Commitment and Randomization in Communication*, arXiv 2410.17503v3 (13 November 2025), end of Section 5: "Whether the conclusion of this result holds when preferences are not supermodular remains an open question." The authors had proved it for supermodular preferences (their Theorem 6). Their version of October 2026 no longer has the question or that theorem, and gives no answer.
- What was known: the model and the theorem for supermodular Senders are theirs. The test by cycles is from Lin and Liu (2024), and prices from the absence of gaining cycles go back to Rochet (1987).
- For markets: where an agency gains by promising how large a share of all bonds gets each rating, unequal ratings for equal bonds can be what serves the agency best.

*Lipnowski and Ravid: plain recommendations.* When an adviser gains from what the client does, whatever the truth is, plain advice to take one action cannot always give the two of them together what richer messages can. The example has six states and five actions.

- Where it was asked: *Cheap Talk With Transparent Motives*, Econometrica 88(4), 2020, Online Supplement, page 6: "Whether this result holds in general for payoff pairs is an open question."
- What was known: the model, the result for what the adviser alone can earn, and that mixtures of two actions are enough for every pair, are theirs.
- What stays open: the example has ties. Whether the statement holds for almost all payoffs is not answered.

How both are checked, and what is not:

- Lean 4 with Mathlib checks both statements whole. They rest on no unfinished step and on no axiom beyond the three usual ones. AI sessions that had no part in the proofs compared the formal statements with the printed words. For the first, that the payoffs named by the paper as highest are reached is shown on paper only.
- Two searches for each question found no earlier answer. Not everything could be opened, and the page says what. If you know an earlier answer, please tell us.
- The proofs were found, written and read by AI systems. No human referee has seen them.

The proofs (PDF, 3 pages each), the Lean files, how to run them and the words of the authors beside our statements are in `proofs/open-problems-solved/`. The new page *Open problems solved* tells both with examples. A new check, `make verify-open-problems`, runs Lean on each such file and reads the axioms behind its theorem.

## v53.13, 26 December 2026, 00:33:46 UTC

Edition v53.13 brings two new background texts, *Are the losers the same people?* with Chapter 10 and *Which shapes can a wrong price have in time?* with Chapter 5, a new Section 5.9.3, and three sentences in Chapters 10 and 11.

What speaks against them, and what is not shown:

- Published studies do not show the shape that is mostly told of a boom (years up, weeks down, a long low) as the usual one, and for house prices they speak against the sudden fall.
- Our first thought about the losers was wrong. We had expected that a small yearly loss keeps the same people in and that a large one needs new ones. In a simple model the size of the loss decides only how fast the money is used up.
- The models have invented figures and have not been tested. No study that we found follows the stake, losses, wages and quitting of the same persons.
- That new people or new income can keep the mistaken in a market was known, and so were the sums on swings of mood. The text says by whom. Many works were read as drafts, in part or as abstracts, and three could not be opened.
- The proofs were written by AI systems and read by other sessions of AI. No human referee has seen them. The ledger has no records of these texts yet.

*Are the losers the same people?* (10 pages, Chapter 10): wages bring new money to those who lose, and it is the rate of quitting that decides whether the persons are the same. A steady error costs its holders little where little is paid out. Under stated conditions, which can end, a part of the mistaken money stays as long as savings go on coming in. In India those who traded and lost in each of five years were 5 per cent of the traders and bore 31 per cent of the net loss, so a small core stays and most of the loss falls on others.

*Which shapes can a wrong price have in time?* (12 pages, Chapter 5): in a model with invented numbers some shapes cannot be. A price does not fall below its value because believers leave, unless units were made or sold by others. A small boom leaves no hole that is both deep and long. The shape that is mostly told is possible but rare. It becomes common if nearly all believers leave at the same time, with loans or without.

## v53.12, 26 December 2026, 00:24:32 UTC

Edition v53.12 brings four new background texts (two with Chapter 7, one each with Chapters 11 and 13), a new Section 13.11, and a new section in *When does a wrong price last?*, the background text of Chapter 6.

What speaks against them, and what is not shown:

- All are models with invented figures. No market has been measured. A forecast of ours that rested on a thought like the one on loans has failed.
- The published studies are mixed on whether holders stay because they do not see the cost. When fees are shown, some investors move and most do not take the cheapest choice. So not seeing the cost is at most a part of the answer.
- Which expectation wins is proved for bets that are cheap to hold, and under conditions: correctors with ample money who look far ahead, figures that can become very bad and that all see, and no strong upward trend. If the bet is dear to hold, the border is derived and computed, and not proved. Three short changes in that section have been read by nobody but their writer.
- The rule that pays by an average of later prices fails if somebody can trade outside it, or if all who should know the value agree on an invented story. No rule that sees neither the value nor the payouts can tell such a story from the truth. The part on payouts is computed, and its proofs have been read by nobody else.
- That bettors must stay long and act quickly to hold down booms that return comes from computed examples, and is not proved.
- Much was known before. That loans alone can make booms and crashes was known. That an end spreads step by step from figures in which it is certain is the thought of Morris and Shin and of Frankel and Pauzner. Hidden fees that survive competition are known from Gabaix and Laibson (2006), and that returns teach slowly is standard statistics. Most studies were read as working copies or abstracts, as the texts say.
- The proofs were written by AI systems and read by other sessions of AI. No human referee has seen them. The ledger has no records of these words yet.

*Why do holders not see what a wrong price costs them?* (19 pages, Chapter 11): those who hold a thing that is too dear get the payout of a cheaper one, and nothing shows them the difference. In an invented example it is 1.33 per cent a year, which returns alone would need about 780 years to show. People who bet against the price push it down only as far as the bet pays. If what is left is too small to be noticed, the holders stay, and the error lasts because it was made smaller. Cheaper betting against prices can then lengthen an error, and showing the cost helps only if enough new buyers read it.

*What do loans add to a wrong price?* (12 pages, Chapter 13; told without formulas in Section 13.11): loans can keep an error alive that would have died without them. With loans above half the price they can do so even where the error could stand still at no height: the price climbs, runs up, breaks and begins again, for as long as the market forgets. Half the price is no rule for lending: it holds for a fixed number of units and nobody who bets against the price, and in one further case. For the others nothing is proved. Correctors whose money lasts and who can trade at every moment end such an error, if the number of units is fixed and their bet begins to pay below the height at which the price runs.

*When does a wrong price last?* (now 34 pages, Chapter 6): the text had left one question open. If a mistake could stay for ever, or could end only because all expect its end, which of the two comes? Let the figures move a little by chance. In the model, if it is cheap to hold a bet against the price, a price that is wrong only because it is wrong does not survive. The mistake then lasts only if, even at the right price, enough people would join to replace those who leave. If the bet is dear to hold, a mistake that lives on its own error can last.

*Can one pay for right prices when nobody ever sees the value?* (15 pages, Chapter 7; in words in Section 12.11.1): shares and houses have no day on which their value is known. In a model one can still pay for right prices, by how a long average of later prices differs from the price that an order got. If every order is under the rule and the correctors all learn the news at the same time, any error below the usual floor can then be an equilibrium, at the least loss for the others. How far such pay can go in practice depends on hidden accounts, on who bears which cost, and on how long things are held.

*How high can a wrong price go, and who stops it?* (8 pages, Chapter 7): in a market where believers buy every unit that is offered, a rise without loans ends only when nobody believes in a higher price or when the believers' own money is used up. People who bet against the price do not always lower it. If their bets are closed before the end and believers spend a given amount of money, the price ends higher than without the bets. If believers want a given number of units it ends the same, and if they chase the price it ends lower.

The page of our results has eleven new entries, 13 to 23, and nothing was taken out.

Chapters 10, 11 and 12 have a few new sentences that lead to the text on holders.

## v53.11, 26 December 2026, 00:08:35 UTC

Edition v53.11 brings four new background texts and four new sections: 3.5.5 in Chapter 3, 10.8.1 in Chapter 10, and 12.2.1 and 12.11.1 in Chapter 12.

What speaks against them, and what is not shown:

- All of it is theory with invented figures. No market has been measured, and no case is offered as support.
- *When does a smaller mistake last longer?* finds no law that smaller means longer. It happens in a model only if the chance of ending rises faster than in proportion to the error. In a model by Doblas-Madrid and Lansing, looser lending makes bubbles last longer, which speaks against a simple reading of ours.
- *Harmless apart, not together* holds for small errors. The number of new believers that one believer wins has been measured for no market.
- The best way to pay correctors needs a day on which the value is known, or a later figure that is right on average. Where that never comes, each of the two rules we looked at has a fault: one wastes money, and the other can be cheated by a group with enough capacity. The best rule for that case is open. The waste is computed and not proved.
- Much was known before. That two causes can be calm apart and swing together was shown by Bélair and Mackey in 1989, and the condition is the old one of the hog cycle. That a stricter limit on loans can lengthen a bubble is known from Gai and Haworth (2024). That prices can be tested only together with a view of the return people expect was written by Fama. The texts say which works we read only in part or could not open.
- The proofs were written by AI systems and read by other sessions of AI. No human referee has seen them. The ledger has no records of these four texts yet.

*Which wrong prices can be found out, and which cannot* (8 pages, Chapter 3): what shows that a price is wrong can be seen before anything has gone wrong. A thing that ends, a second thing like it, or payouts that come steadily shorten the wait for proof. Where a whole kind is dear alike and nobody knows what return people ask for, or where nothing is paid and no date is promised, prices and payouts can never show it. This is about proof, and not about what makes a mistake end.

*Harmless apart, not together* (10 pages, Chapter 10): a mistaken belief that wins fewer than one new believer for each one lost dies out. So do swings from late supply that answers less strongly than demand. Together they can keep a price swinging between too high and too low.

*When does a smaller mistake last longer?* (8 pages, Chapter 12): some wrong prices are ended by their own size, because holders fail on their loans, new units flood the market, or people notice. A remedy that takes away the size then takes away a part of the end. Chapter 12 has a list for six such ends, and says what to put beside a remedy on the size.

*The best way to pay those who correct prices* (21 pages, Chapters 7 and 12): for each error there is a least sum that the other traders must lose. For normal news it is met by one simple rule: raise every gain and every loss of the correctors by the same share. Doubling them halves the typical miss and costs the others about twice as much. Money for being present buys nothing in this model, and money for capacity costs more than it must.

## v53.10, 26 December 2026, 00:01:14 UTC

Edition v53.10 brings two new background texts, a new section in Chapter 7, and a correction to Chapters 1 and 6.

What speaks against them, and what is not shown:

- All of it is about models, with invented examples. No market has been measured, and no case is offered as support.
- By our own count a wider account, of which the model of *When does a wrong price last?* is the core, explains none of 43 published findings that speak against results in this book better than accounts in print. Section 7.8 has not been held against published studies. For *What ends a mistake that feeds itself?* no case was looked up.
- Some statements are computed and not proved, and the texts say which. In *What ends a mistake that feeds itself?* these are the returns of the mistake and all that is said about correctors who foresee the falls, apart from the standing error.
- Much was known before, among it that foresight moves an end forward and that crises can come because they are expected. The texts say by whom, and which works we read only in part or could not open.
- The proofs were written by AI systems and read by other sessions of AI. No human referee has seen them. The ledger has no records of these new texts yet.

*When does a wrong price last?* (26 pages, Chapter 6), in a model without loans to believers:

- An error can stand still only if there is an error, no larger than the one at which the money of correctors keeps its size, at which believers win at least as many people as they lose.
- A belief that spreads at the right price keeps an error alive from every start. A belief that lives on its own error needs an error of a certain size, and it matters where correctors stop.
- If such a belief meets a bet that pays slowly, the end can come for no other reason than that it is expected. Which expectation wins is open.
- An error may be cheap to end and still stay. A small corrector cannot end it. In the markets studied, all invented, a large one gains more by keeping it, if later gains count as much as early ones.

*What ends a mistake that feeds itself?* (9 pages, Chapter 8):

- A high price leaves a stock behind, such as houses or new shares. If the stock lasts longer than the belief, enough correctors who come at once can press the price down and hold it until belief has sunk below the stock. Then nobody has to hold it. The error must be high enough for this, and the text gives the height.
- If a few believers hold out longer than the stock, the end is only a pause, and the mistake returns with no new cause. A long quiet time does not show that a mistake has been unlearnt.
- In the two examples computed with a small bill, correctors who foresee the falls cut the booms down, and the error then stays near its standing level, with a higher mean than with nobody betting.

*When the value can only be learned* (Section 7.8): some prices have nothing equal beside them, and only the payouts tell whether they are right. While such an error grows fast enough, no bet against it pays, not even for those who know the value. Once it has stopped growing, doubt fades slowly, and the bill for betting does not fade.

Corrected: Chapters 1 and 6 said that our theory has a hole, or no theorem, where people follow the price. That had been out of date since v53.7. They now say that we have theorems on when such errors can last, that none of the numbers that decide has been measured by us, and what is still missing.

In the ledger: 80 records of readings of the three texts that were new in v53.9, on 45 items. The readings found real faults before print, among them years 3.6 times too short in the proposition on doubt under the linear rule in *When nobody knows*, a first proof of the least wait that did not hold, and half of a theorem in *Who stays to correct?* that was not proved. All were changed before print. Some repairs, in a reader's own words, have been read by nobody else, and Section 7.3 of *When nobody knows* has not been read by a second reader at all.

## v53.9, 25 December 2026, 23:13:12 UTC

Edition v53.9 brings three new background texts, and three new sections: 3.5.4 in Chapter 3, and 9.3.2 and 9.3.3 in Chapter 9.

What speaks against them, and what is not shown:

- For *When nobody knows*, forecasts were fixed before the studies were searched. None has found support. Most could not be tested, and one study can be read as speaking against. The other two texts have not been held one by one against published studies.
- They are statements about models, with invented examples. No figure in them has been measured, and we made no test on market data.
- The proofs were written by AI systems and read by other sessions of AI. No human referee has seen them. The ledger has no records of these texts yet.
- Much of what they build on is old, and the texts say what. For *Who stays to correct?* no wider search was made. For the others some older works could not be opened.

*When nobody knows* (50 pages, and Sections 9.3.2 and 9.3.3):

- An order moves a price because somebody behind it may know something. If in truth nobody does, the orders move the price for nothing. In models, prices and orders can look just the same as if somebody knew, until the value is shown, while the error grows.
- If people reason rightly about the chance that somebody knows, the typical size of this error has a limit. At even chances it is at most half of the spread of the value.
- A price that is too high does not fall fast because its believers run out. A fast fall in which nothing is learnt needs another cause, and in the model there are five.
- Some statements in the text were computed or argued only, and are marked so where they stand. No verdict on the accounts of others in Chapter 9 has changed.

*Why an absurd price cannot be refuted in time* (7 pages, and Section 3.5.4):

- For a price that is too high to be right after all, payouts must grow faster than they do. The extra growth that this asks for is never more than the usual payout yield, however absurd the price is. So a wait for proof from payouts has a floor that no size of the price can lower.
- With a yield of 4 per cent and payouts that wander by 10 per cent a year, the wait is at least 17 years for any price, and 68 years for a price of twice the value. Where payouts are steady it is short.
- This does not bind somebody who knows the value in another way. It is about the claim that the price is right now. The claim that it was right all along can be refuted sooner.

*Who stays to correct?* (5 pages, Chapter 6):

- Correctors live on wrong prices, so correction that works leaves its own workers with nothing to earn.
- In a model of a mistake that renews itself, the long-run mean error is set by how fast the money of correctors leaves and by what an error earns them, and not by how eager the believers are. If that error is larger than the full size of the mistake, the correctors die out. More money at the start mostly buys quiet years.
- The mistake ends for good only if no new believers come from outside, and correctors stay at least as long as believers, also while nothing is earned.

Also in this edition: 14 records in the ledger of readings, for *Can more correction keep a price wrong?*, new in v53.8. Two of them say that a theorem was false as the draft had it. The printed text has the right conditions.

## v53.8, 25 December 2026, 22:42:34 UTC

Edition v53.8 brings one new background text, *Can more correction keep a price wrong?* (16 pages, with its programs). It joins results for Chapters 6, 7, 9 and 10. It also has a second search of published studies for four of our results.

What speaks against the new text, or is not shown:

- No figure in it has been measured, and no forecast from it has been made or tested.
- By our own count, made after all outcomes were known, it explains none of 43 published findings against our results better than accounts already in print. Several speak against it.
- The pattern is known from the spraying of forests against insects and from epidemics. The text says what else was known, and which works we read only in part or could not open.
- That the error would have ended without correctors is proved only for the simplest case, where people are won only by the price and new units answer at once in a straight line. For others it is computed.
- The proofs were written by AI systems and read by other sessions of AI. No human referee has seen them. The ledger has no records of this text yet.

What it says, in a model:

- A high price calls out new units of the thing. Where these outlast the belief, and each believer does not win too many others, they end the mistake in one boom and bust.
- Correctors who sell only while the bet pays hold the price a little too high. Few new units come, and the small error stands for as long as their money lasts.
- One condition says when a wrong price can stand still at all, and several borders from other chapters are cases of it.

Four results of ours were searched a second time in published studies, with 39 searches. No support was found for any of them. Four studies were added. None of them can tell, and no verdict changed:

- Better correction can end in none (Chapter 6), dearer correcting and the error (Chapter 7), taking back the last change (Chapter 8): the studies still speak against these results or their use.
- What knowledge that goes stale is worth (Chapter 4): still no study that measures it. That result stays untested.
- One reader, an AI that had not searched, read the new studies. There was no second reader, because nothing became kinder to us.

Also in this edition: 32 records in the ledger of readings, 30 of them for *What keeps an error alive when people follow the price*, new in v53.7.

## v53.7, 25 December 2026, 22:12:22 UTC

Edition v53.7 brings one new background text, *What keeps an error alive when people follow the price* (33 pages, with its programs). It joins results for Chapters 6, 8, 9 and 10. The texts of the chapters do not change.

What the text says, in models:

- A price can be held up by people who buy because it has risen. By themselves, if they add less than the whole of a rise, they enlarge another mistake but do not make it outlive that mistake without news, unless the price has been below the value before.
- What keeps a large error alive for good is a mistake that renews itself. Each person who gives it up must have won about one successor, and more than one where new units can be made.
- Suppose that nothing brings believers or good news from outside, and that the price has a bound and does not fall below the value. Then below that number no error can stand for ever at a given height without a break. Very eager followers can bring errors back after a break, but only out of a crowd that can be won again without limit.

What it does not show:

- Neither number has been measured by us. For this text no studies were searched for. Those found for the chapters touch it at five points, and all five are unwelcome to us or cannot tell.
- Gaps between twin shares closed much faster than one of the limits allows if betting against them costs little. This leans against free entry at a small cost, and it does not settle it.
- That a mistake needs successors is known from work by Lux. The text says what else was known, and which works we could not open.
- The proofs were written by AI systems and read by other sessions of AI, and no human referee has seen them. The programs try the theorems on invented markets and prove nothing. The ledger has no records of this text yet.

Also in this edition: fourteen records in the ledger of readings, among them those for *Two accounts for the least error*, the background text of Section 7.7.

## v53.6, 25 December 2026, 21:57:16 UTC

Edition v53.6 is small. It corrects a false number in the note of v53.5, and it shows, study by study, how our forecasts on newer ideas came out. Of the 30 that are settled, none came out for us. No theorem changes, and no verdict in the tables of evidence.

A false number in the title and the note of v53.5: we said that eight verdicts changed in that edition. It was 18, all on accounts of others, two on whole accounts and 16 on single studies. The chapters and the page on evidence had them right. The note left out ten single studies in Chapter 9, all of them now mixed:

- Seven no longer speak against an account, by the rule that we made after the outcomes were known: Chan (2003), Farmer and Lillo (2004), Savor (2012), Amromin and Sharpe (2014), Gilder, Shackleton and Taylor (2014), Kudryavtsev (2021), and Sato and Kanazawa (2025).
- Three no longer support one: Carvalho, Klagge and Moench (2011), Rambaldi, Pennesi and Lillo (2015), and Barber and others (2022).

What speaks against us (Section 14.11):

- Four forecasts fell, all on few or weak figures. Of a fifth, two parts fell while its main claim was not tested.
- The other 25 have no outcome: 21 could not be tested, and four stayed undecided. That is no support, and in 15 of these 25 the figures that we did find lean against us. In v53.5 it was twelve of 24.
- A new table of about three and a half pages lists the forecasts that fell and those that lean against us. For each it says what we had expected, what was found and in which study.
- Five of the forecasts without an outcome would have fallen if we had read a word differently, or had chosen another rule or estimate. The section names them.
- One forecast is new in the count: that prices jump more at the report of a firm that reports only every half year. It could not be tested, and what was found leans against us.

The page of predictions:

- It now has the outcomes of all forecasts but one. That one was frozen and will not be searched for, since nearly everybody expects the same sign as we do. It has no outcome.
- It counts 30 finished forecasts and four that fell. In v53.5 it was behind Section 14.11. The two counts of 30 do not cover quite the same forecasts, and the page says which differ.
- Thirteen files with forecasts and their additions are published with it, unchanged. Everybody can compare them with the fingerprints that were public before.

Also new are three reports by second readers, all of them AIs: on two studies whose verdict in Chapter 13 changed in v53.5, and on the new table. The last one led to changes in the table before it was printed.

What changed, chapter by chapter:

- New version: Chapter 14, *Open questions* (30 pages). The table in Section 14.11, with 42 more entries in the list of sources. The table of other open questions is now Table 14.5.

## v53.5, 25 December 2026, 21:45:06 UTC

Edition v53.5 first tells what speaks against us. Of 29 forecasts of ours on newer ideas that are settled by now, none came out for us. The edition also changes 18 verdicts on accounts of others, two on whole accounts and 16 on single studies, corrects places that said too much, and adds one section with two theorems of our own. No theorem that was in print is withdrawn, but one gets a condition that was missing in its words.

What became of our forecasts (Section 14.11). They were written down, by our own records, before the searches for studies that were to test them. Four fell, all on few or weak figures:

- Lasting gaps are ended at a yearly chance that can be counted beforehand.
- New units, issued because a thing is dear, explain how fast its gap closes.
- Where finding out is dearer, prices move more at the news while the slow drift afterwards stays.
- Limits on home loans by the income of the buyer slow house prices more than limits by the value of the home.

Of a fifth, two parts fell while its main claim was not tested. The other 24 have no outcome: 20 could not be tested, and four stayed undecided. That is no support, and in twelve of these 24 the figures that we did find lean against us. The page of predictions now tells of three more outcomes: whether the manager keeps the assets when a British investment trust ends by a merger (not tested), whether others of a firm's kind that had risen do worse after a surprise about it (undecided, with one study that can be read as a case against), and whether gaps that everybody can see shrink when it gets cheaper to look into a firm (not decided, leaning against us).

Verdicts that changed, all of them on accounts of others and none on a result of ours.

On two whole accounts, in Chapter 9, from *speaks against* to *mixed*, by a rule that we made after the outcomes were known:

- Too few on the other side as the source of fast moves.
- Large orders as the source of very large moves.

The rule is that doubt may not help us, also where an account of others is judged. Read harshly, the studies would still speak against both. Of 24 accounts of others, studies now speak against 5 and are mixed on 12, where it was 7 and 10.

On ten single studies, in Chapter 9, all of them now *mixed*:

- Seven no longer speak against an account, by the same rule: Gilder, Shackleton and Taylor (2014), Chan (2003), Kudryavtsev (2021), Savor (2012), Farmer and Lillo (2004), Sato and Kanazawa (2025), and Amromin and Sharpe (2014).
- Three no longer support one: Carvalho, Klagge and Moench (2011), Barber and others (2022), and Rambaldi, Pennesi and Lillo (2015).

On six single studies, in Section 13.8. No verdict on a whole account changes there.

- Two studies no longer count as support for the account that rests on middlemen short of capital: Manconi, Massa and Yasuda (2012), and Lewis, Longstaff and Petrasek (2021). Both are now mixed.
- Two no longer count as support for the account that errors stand because too little is known: Ivković, Kim and Muravyev (2025), and Chen, Kelly and Wu (2020). Both are now mixed, so no study that we found shows this cleanly.
- Two no longer count against the account that the return people ask for moves in all markets together: Greenwood and Hanson (2013), now mixed, and Baron and Xiong (2017), now cannot tell. We now call the evidence on this account divided.

Said too much, or without a source, in v53.4:

- Section 13.10: the limit to how far a price can stay away also needs that the money of those who know the value never runs out. The condition was not written down. The new words are not in the ledger of readings yet.
- Section 13.8 and the page on evidence said that betting against certain shares was as hard as before. That had no source and is taken out.
- Section 11.1 said more than the model shows. Where newcomers bring an old mistake from outside, a part of it stays for good, and not all of it.
- Sections 6.4.2, 6.6 and 6.7: what day traders in Taiwan did is told more exactly. Those who had lost gave up hardly more often than those who had won, which counts against using our result on correction that drives away its payers.
- Section 7.3.12: we now say that we remembered the direction of one finding when we wrote the prediction that it was held against.
- Chapter 5: a laboratory study in which prices did not follow the average mistake (Camerer 1987) is told more exactly.

New:

- *How small a hidden error can be made, and who pays* (Section 7.7, with the background text *Two accounts for the least error*). In one model of a market two floors lie under an error that only a few can see. If correctors live on what they gain at the price, the error cannot be less than free entry leaves, and drawing a lot does not help. If fees may be paid too, the error can be smaller, but then those who trade for other reasons must lose more, and there is a least sum for each accuracy.
- What it does not show. Each floor has conditions of its own, and the section names cases where it fails. Nothing in it is measured. The trade-off between accuracy and what the uninformed lose was in print before, in other markets, and the section names the works. The proofs were written by an AI and read once by another run of the same AI, and no human referee has read them.

What changed, chapter by chapter:

- New version: Chapter 5, *How prices go wrong*. The section on evidence, as above.
- New version: Chapter 6, *Why correction fails*. Sections 6.4.2, 6.6 and 6.7, as above.
- New version: Chapter 7, *The size of the error*. Section 7.7 is new and last, so no section number changes. Sections 7.3.5 and 7.3.12 tell of two forecasts.
- New version: Chapter 9, *Fast moves without news*. The two verdicts, and in Sections 9.2 and 9.4 a figure that now has its wide margin beside it.
- New version: Chapter 11, *Learning*. One sentence in Section 11.1.
- New version: Chapter 13, *Different markets*. Sections 13.8 and 13.10, as above.
- New version: Chapter 14, *Open questions*. Section 14.11, as above.
- New background text: *Two accounts for the least error*, with Chapter 7.

Corrected on 25 December 2026, after the release: this note and its title first said that eight verdicts had changed, and left out the ten single studies in Chapter 9. The texts of the edition were right.

## v53.4, 25 December 2026, 21:21:09 UTC

Edition v53.4 is small: Chapter 13 has a new last section, with a theorem of our own. No other theorem and no figure of the monograph changes.

New:

- *How far the price of a lasting thing can stay away* (Section 13.10). If a thing pays for ever, and people who know its value may come and go at any moment, a visible error in its price cannot leave a range that depends on two numbers: what the thing pays out in a year, and what such people ask to gain in a year before they come. In an example with invented numbers the price stays between 56 per cent of the value and 5 times the value. For the upper end the payout must be larger than what these people ask for, and the price must stay below some multiple of the value.
- What it does not show. We have shown for no real market that the conditions hold, and we have not held the range against measured gaps. Published studies speak against the idea that free entry closes gaps in this way (Section 7.4). The lower end is known for closed-end funds with a yearly charge. We did not find the upper end in one search of about twenty sources, and two near works we have not read whole. The proof was written and checked by AI, and no human referee has read it.

Two forecasts of ours (Section 13.8), written down, by our own records, before the searches for studies that were to test them:

- People make one and the same mistake everywhere, taking each change to last longer than it does. Not tested, since no study that we found meets our conditions. What comes nearest speaks mostly against it.
- The rights of the holder tell beforehand which gaps between like claims are large. Not tested. One study near the question does not look like it.

That a forecast is not tested is no support for it.

What changed, chapter by chapter:

- New version: Chapter 13, *Different markets* (20 pages). Section 13.10 is new and last, so no section number changes. Section 13.8 tells the outcomes of the two forecasts, and the first pages no longer say that the chapter brings no theorem.

## v53.3, 25 December 2026, 20:35:58 UTC

Edition v53.3 prints what became of four forecasts of ours, none of which came out for us, and corrects two places that said too much. No theorem changes.

The four forecasts were written down, by our own records, before the searches for studies that were to test them:

- *How long a visible error must last* (Section 6.7). In a model of ours the yearly bill of betting against an error sets a shortest life for it. By the letter of our rules the forecast is untested. The nearest cases in published studies speak against it: twin shares, and three of four American cases in which a part was worth more than the whole, closed much sooner than the bill would ask for. It was our own rules that kept these cases out.
- *Which sudden moves come back* (Section 9.4). Not confirmed. In the one comparison that we could make, less had come back in a whole market than in single shares, and we had expected more. On trades forced by a published rule the only study that counts by our rules speaks against us, which is too few for a verdict.
- *Payments for ending a gap between share classes* (Section 8.4). Not tested. Such gaps often ended without any payment to the owner in control.
- *Closed-end funds after years with a large gap* (Section 8.4). Not tested. What is known of British funds in 2016 leans against it.

The files with these forecasts are now in the folders of their chapters, unchanged. For the last one the fingerprint was not public when the search began. Our searches were not complete, and all verdicts were given by AI.

Said too much in v53.2:

- Section 5.4.2 said as a fact that a rise brings in more followers. It is an assumption. We tried to test it and could not. The file with that forecast is printed with the chapter too.
- Section 12.11 and the background text *What helps* left out a limit of a rule of ours. The rule cannot be milked only if every trader is under it. If one of two partners is outside, the two can collect a share of the difference between price and value by trading with each other, as often as they like. In the example of Section 12.11 the share is 84 per cent.

What changed, chapter by chapter:

- New version: Chapter 5, *How prices go wrong*. Section 5.4.2 as above.
- New version: Chapter 6, *Why correction fails*. Section 6.7 tells the outcome of the forecast on how long a visible error must last.
- New version: Chapter 8, *How long errors last*. Section 8.4 tells the outcomes of the forecasts on payments and on closed-end funds.
- New version: Chapter 9, *Fast moves without news*. Section 9.4 tells the outcome of the forecast on which moves come back.
- New version: Chapter 12, *Remedies*. Section 12.11 as above.

## v53.2, 25 December 2026, 20:05:29 UTC

Edition v53.2 corrects sentences that were false or said too much in edition v53.1, and prints two outcomes that go against results or forecasts of ours. No theorem changes.

Against us:

- *Correctors who end their own pay* (Section 6.3.5). This result of ours has now been held against published studies. Three laboratory studies speak against its use: where it was made easier to bet against a price that was too high, the overpricing tended to end sooner, not later. The theorem is not refuted. The prediction is printed with the chapter, and its fingerprint has been public since 25 December 2026. That it was written before the search rests on our own records. All verdicts were given by AI.
- *How long gaps last* (Section 8.4). We had forecast that lasting gaps are ended at a yearly chance that can be counted beforehand. For American closed-end funds the forecast failed, on weak evidence. The two files with our predictions for Section 8.4, `PREDICTION_ENDS.md` and `PREDICTION_UNITS.md`, are now printed with the chapter, unchanged. Their fingerprints have been public since 25 December 2026.

Wrong as printed in v53.1:

- Section 1.8 called it open whether the correction of a visible error can end itself. Since v53.0 a model of ours in Chapter 6 has it. Open is whether it happens in a real market.
- Section 12.13, which the note of v53.1 called not settled. It used a laboratory study of public reports with 16 to 20 traders against a rule for one possible buyer. The rule that applies is the one for any number of buyers. It needs a price that is the best public estimate, and in that study the price was not. So the rule gave no protection there, and Section 12.12 now names the condition. The figures 30 and 10 were called typical misses. They are standard deviations; by the authors' formula the average misses are 22.0 and 7.9.
- Section 13.7 said that only two of our results had been held against published figures. Many more have, in the chapters where they stand, and several of them have studies against them.
- The table in Section 13.5 gave the bounds of the gap for Unilever to Royal Dutch and Shell too. Theirs are -36 to +20 per cent.
- Chapters 7 and 13 spoke of 29 kinds of small gap. They are 29 gaps of seven kinds.
- Section 3.7: shares for residents of China cost on average 422 per cent more than those for foreigners from April 1993 to December 2001, and not 420 from 1993 to 2000.
- Chapters 7 and 12 said in places that the error is twice the capacity cost. It is the mean square of the error.
- Chapter 6 said of experienced day traders in Taiwan that 95.3 per cent of those who had lost so far, and 96.4 of those who had won, traded again within twelve months. It did not say that this holds for those who had traded in the month before. Neither Chapter 6 nor Chapter 10 said that it is counted anew each month. So the figures do not show that losers stay for years. They show that losers stop only somewhat more often than winners.

New:

- Section 11.9.5 and a background text, *What teaches a crowd?*, with its programs. It is a model of what makes a crowd give up a mistake that everybody can see: a sharp fall, time, or the level of the price. Newcomers who bring the old mistake from outside keep a part of it for good. Nothing in it is measured, and no human referee has read the proofs.

What changed, chapter by chapter:

- New version: Chapter 1, *Introduction*. Section 1.8 as above. Where nobody is mistaken, the text now says rational bubble.
- New version: Chapter 4, *What keeps prices right*. Section 4.4 says what has to be shown before our results on free entry are used for a real market.
- New version: Chapter 13, *Different markets*. Sections 13.2, 13.5 and 13.7 as above. The share of football matches with a sure gain now stands beside the much smaller share at the least favourable odds (Section 13.8).
- New version: Chapter 2, *The right price* (29 pages). Where nobody is mistaken, the text now says rational bubble and not only bubble (Section 2.5). One figure, on prices against earnings from 1985 to 2015, now has its error beside it: 63 per cent, with an error of 15 points (Section 2.4).
- New version: Chapter 3, *Seeing a wrong price* (29 pages). For the slow swings of whole markets we no longer give mistakes more weight than a required return that moves. We had not weighed that large asset managers answer surveys the other way (Section 3.8). Shares for residents of China cost on average 422 per cent more than those for foreigners, from April 1993 to December 2001, and not 420 from 1993 to 2000 (Section 3.7).
- New version: Chapter 5, *How prices go wrong* (30 pages). The first section now names all four sums of ours and not only one, and says that the ideas behind them are known. Where nobody is mistaken the text now says rational bubble.
- New version: Chapter 6, *Why correction fails* (41 pages). A first test of one result went against its use in real markets: that correctors can end their own pay by taking away the fall that would have taught the crowd. In three laboratory studies the overpricing tended to end sooner, not later, where it was made easier to bet against a price that was too high (Sections 6.3.5 and 6.6). On a few rivals who hold back, the text now says that we have not shown that three are few enough in the laboratory markets that we found (Section 6.4).
- New version: Chapter 7, *The size of the error* (42 pages). Where the results on free entry fail is now said more plainly: in the studies that we found their conditions were never all shown to be met, and several findings do not fit (Section 7.3). In Section 7.4 one more finding is counted against the result on free entry: the gaps between shares and their options hardly went together from firm to firm.
- New version: Chapter 8, *How long errors last* (37 pages). A forecast of ours failed, on weak evidence: that lasting gaps are ended at a yearly chance that can be counted beforehand (Section 8.4). Three laboratory studies speak against using one result of Chapter 6 for real markets, and Section 8.5 now says so. A fourth way is named by which a corrector can be paid: payments that come piece by piece (Section 8.1).
- New version: Chapter 9, *Fast moves without news* (22 pages). A limit of our borders is now told (Sections 9.2 and 9.4): they test how much of a move comes back on average, and not how many of the moves were errors.
- New version: Chapter 10, *Winners and losers* (20 pages). New are figures from India (Section 10.4), a forecast of ours that is not tested and that the known cases would have brought down without a rule that is kind to it (Section 10.11), and a plainer word on where the results on free entry can be used (Section 10.4).
- New version: Chapter 11, *Learning* (27 pages). New is Section 11.9.5: what teaches a crowd that shares a mistake, a sharp fall, time or the level of the price; how a study could tell; and a model in which newcomers who bring the old mistake from outside keep a part of it for good. Nothing in it is measured.
- New version: Chapter 12, *Remedies* (30 pages). A rule of ours on safe reports holds only if the price is the best public estimate, and in one laboratory market it was not, so the rule gave no protection there (Sections 12.12 and 12.13). The largest premium of the Bitcoin trust now stands beside its largest discount.
- New version: Chapter 14, *Open questions* (25 pages). Three laboratory studies speak against using one result of ours, on correctors who end their own pay, for real markets (Section 14.6.1). A second way in which an error can stay in a model is now named: newcomers who bring the old mistake from outside. The counts of the evidence were made again, with one more result that studies speak against, and eight forecasts on newer ideas are told of. Two of them fell and none came out for us (Section 14.11).

## v53.1, 25 December 2026, 19:24:40 UTC

Edition v53.1 corrects errors of edition v53.0. No theorem changes.

Wrong as printed in v53.0:

- A reading of ours is taken back: that markets learn rules faster than ways of erring. Published studies do not bear it out. It stood in Chapters 11, 12 and 14 and in the background texts *Do markets learn?* and *Absurd prices*.
- Section 2.3 said that in Barro's model prices do not swing at all if the chance of a disaster stays the same. That is true of the price divided by the payment, and not of the price.
- Section 6.1 said that the two errors of a price add up. They do so with their directions, so one can hide a part of the other.
- Section 6.4 said that, if the public has to learn how strongly correctors trade, silence lasts only where being there costs something. In our computations it can last without such a cost too, if the correctors as a group are too wary of risk for any correction.
- Section 8.4 said that what can be seen of the push that runs dry is held against studies in Chapter 4. No study judged there follows correctors until they leave, so that check was not made, and the push has not been tested.
- Chapter 11 and *Do markets learn?* (Section 9.4) said 64 years where the sum gives 46. The background text also had 43 where it gives 32.
- Section 9.4 said that a computer that reads the stories found an event on 17 per cent of the days with the largest moves, against 13 on other days. The 13 is for all days.
- *How long can a mistake last* (Section 5.7) said that delays of 15 and 12 years are enough. They just fall short: it takes 15.3 and 12.1. Section 11.3 said that the evidence leans against the rule discussed there. The study from Taiwan does not decide about it, and we found no evidence that helps the rule.
- *When correction stops* (Section 8) said that shares are kept right against each other. They are corrected against each other, and each corrected difference keeps an error.
- *When correctors end their own pay* said that there are other equilibria if b ≥ k. It should be b > k. No theorem is touched.
- Chapters 6 and 14 cite *When correctors end their own pay*, but their lists of our works left it out.
- The page of main results called it an open question whether the correction of a visible error can end itself. In a model it can, and what is open is whether it does so in a real market.
- Chapters 11 and 14 and *Do markets learn?* credited the rate 0.996 a month to the article of Nakov and Nuño (2015). It is that of their discussion paper of 2012; the article takes about 40 years in the market, not about 20.
- The figures from Bradley and others on closed-end funds that were attacked were those of an older draft. By the draft of December 2008 the mean discount of those that stayed closed was 14, 13 and 10 per cent one, two and three years later, and not 16 to 19. So Chapter 12 no longer says that the funds that were opened account for most of the fall. Against funds that nobody attacked, those that stayed closed stood 3.4 points lower after one year, and that was gone from the second year on. *What helps*, *How wrong can a price be?*, *The record* and *The same thing at two prices* are corrected too.

Not said in v53.0:

- Section 7.5: that there is an equilibrium when learning costs something is only computed, and not proved.
- Section 7.3: in the prediction on wider price steps, which failed, we may have named the wrong cost. We saw this only after the outcome.

What changed, chapter by chapter:

- New version: Chapter 4, *What keeps prices right* (39 pages). Conditions of the sources, and the parameters of the examples, are now printed where they were left out, in 28 places. No result and no number changes.
- New version: Chapter 5, *How prices go wrong* (30 pages). One sentence was made exact: most of the studies in line with us are told in Section 5.10, and not all.
- New version: Chapter 6, *Why correction fails* (40 pages). Two sentences were wrong and are corrected. Two errors in one price need not add to its distance from the value, since one can hide a part of the other (Section 6.1). And if the public has to learn how strongly correctors trade, silence can, in our computations, last also where being there costs nothing (Section 6.4). Conditions that were missing were added to other statements in Sections 6.1 and 6.3 to 6.5.
- New version: Chapter 7, *The size of the error* (40 pages). Conditions that were missing were added to several statements. A fourth gap in the proofs is named: that there is an equilibrium when learning costs something we have only computed (Section 7.5). On the wider price steps, where our prediction failed, we now say that we may have named the wrong cost, and that we saw this only after the outcome (Section 7.3). The figure of one study on gaps between shares and their options is now given in per cent of the price (Section 7.4).
- New version: Chapter 8, *How long errors last* (36 pages). In the table of Section 8.1 two figures on Chinese shares are now said to come from two studies with different firms and dates. The statements that more money makes nobody wait longer for a given size have got their missing condition: the mistake fades at a speed of its own (Section 8.3). Where the end answers to the gap that people see, the proof does not hold. Section 8.4 now says that the push that runs dry has not been tested; it had said that what can be seen of it is held against studies in Chapter 4.
- New version: Chapter 11, *Learning* (25 pages). The reading that markets learn rules faster than ways of erring is taken back, since published studies do not bear it out (Sections 11.9.4 and 11.10). One number in Section 11.9.2 is corrected, 46 years in place of 64.
- New version: Chapter 12, *Remedies* (30 pages). A passage that built on a reading of Chapter 11 was replaced, since that reading is taken back: that markets learn rules faster than ways of erring. The figures of one study on closed-end funds that were attacked are now those of its draft of December 2008 and not of an older one (Section 12.4).
- New version: Chapter 14, *Open questions* (25 pages). A reading of ours on learning is taken back here as in Chapter 11: that markets learn rules faster than ways of erring. What a known rule loses is now counted from the printed article of McLean and Pontiff and not from its draft: about 55 per cent, where we had about four tenths (Section 14.10).

Known and not yet corrected:

- Chapter 12 (Section 12.13) counts a study of public reports against a rule of ours on reports that can do no harm. For so large a share the rule holds with only one possible buyer (Section 12.12), and the study had 16 to 20 traders. So it may not test the rule. We have not settled this.
- Two pointers in Chapter 13 lead to places that do not have what they promise: that on the 29 small gaps, since Section 4.2.7 tells of 32 from a later version, and that of our own account that people make the same mistakes in all markets, to Section 13.2.
- In the list of sources of Chapter 10, the note on Berk and van Binsbergen names a draft of 2013. The text cites the version of 2014.

## v53.0, 25 December 2026, 18:55:46 UTC

Edition v53.0 prints what published studies say for and against our results, chapter by chapter, and corrects a corollary that was false as printed in one case.

- Held against published studies: Chapters 2 to 14 now each have a section on this, all but Chapter 14 with a table of the main studies. All studies and reasons are in `monograph/EVIDENCE.md`, the unwelcome first. For none of our results are the studies, taken together, on its side. The predictions were written down before the search. Their fingerprints were made public on 25 December 2026, after the searches had begun, and the files in the chapters agree with them. All verdicts were given by AI.
- New version: Chapter 2, *The right price* (29 pages). It now holds its results against published studies, for and against, in a new Section 2.7.
- New version: Chapter 3, *Seeing a wrong price* (29 pages). It now holds its results against published studies, for and against, in a new Section 3.7. The studies are mixed on two and cannot tell on two.
- New version: Chapter 4, *What keeps prices right* (38 pages). It now holds its results against published studies, for and against, in a new Section 4.4. The studies speak against one result, the error that free entry leaves, are mixed on two and cannot tell on two. No theorem is refuted, and none is confirmed.
- New version: Chapter 5, *How prices go wrong* (30 pages). It now holds its results against published studies, for and against, in a new Section 5.10. The studies are mixed on four.
- New version: Chapter 6, *Why correction fails* (40 pages). It now holds its results against published studies, for and against, in a new Section 6.6. The studies speak against two, are mixed on one and cannot tell on three. New too is a model in Section 6.3.5: correctors of a visible error take away the fall of the price that would have taught a mistaken crowd, and with it their own pay. How the crowd learns is assumed.
- New version: Chapter 7, *The size of the error* (40 pages). It now holds its results against published studies, for and against, in a new Section 7.4. The studies speak against two, are mixed on three and cannot tell on two.
- New version: Chapter 8, *How long errors last* (35 pages). It now holds its results against published studies, for and against, in a new Section 8.4. The studies speak against three, are mixed on two and cannot tell on one. Whether correction of a visible error can stop by itself is no longer called open without a condition: a model in Chapter 6 has it.
- New version: Chapter 9, *Fast moves without news* (22 pages). It now holds the accounts of others that it orders against published studies, for and against, in a new Section 9.4. The studies speak against seven, are mixed on four and cannot tell on two.
- New version: Chapter 10, *Winners and losers* (19 pages). It now holds its results against published studies, for and against, in a new Section 10.10. The studies speak against one, are mixed on one and cannot tell on two.
- New version: Chapter 11, *Learning* (25 pages). It now holds its results against published studies, for and against, in a new Section 11.10. The studies speak against one, are mixed on one and cannot tell on two.
- New version: Chapter 12, *Remedies* (30 pages). It now holds its results against published studies, for and against, in a new Section 12.13. The studies are mixed on two and cannot tell on three.
- New version: Chapter 13, *Different markets* (17 pages). It now holds the accounts of others that it orders against published studies, for and against, in a new Section 13.8. The studies are mixed on six. They speak against the one account that we added ourselves.
- New version: Chapter 14, *Open questions* (25 pages). It now says in a new Section 14.11 what published studies can and cannot say about a chapter that has no result of its own. On two points they showed that the chapter had called too much open. Whether the correction of a visible error can stop by itself is answered in one model of ours, for a crowd that learns from a large fall of the price. What is missing now is named: a measurement of which falls teach a crowd, a model with people who follow the price, and a case.
- New background text: *When correctors end their own pay*, with its proofs and programs. In a model, people who correct an error that everybody can see take away the fall of the price that would have ended it, and the error stays. It needs a crowd that gives up its mistake after a large fall and not after a small one. Nobody has measured that, as far as we found. No human referee has read the proofs.
- False as printed until now: Corollary `sx:cor:cheap` (cheap trading) in *The new results* said that the share of the revenue spent on trading is larger at every finite capacity than in the limit. This holds if $a>0$. If $a=0$, which the section allows, the share is the same at every capacity.
- False as printed until now in Chapter 4: seven statements left out a condition or said too much. For example, the second of the four laws needs news that keeps trickling in and that nobody knows beforehand, and the third holds where trading itself costs nothing. The range of fees with a single insider shrinks to nothing as auctions become more and more frequent, if nobody can see how many have entered; we had said that it disappears when they are frequent. The last one stood on the page of main results too.
- False in edition v52.0, on the page of main results: Result 4 said that more small investors do not bring the gap to its limit if one investor keeps half of the money. They need not, but they can. Result 9 said that with a lease that ends the mean square is $2k$ only in a steady market. Steadiness is enough, and it is not needed.
- Edition v52.0 corrected an error of fact in Chapter 1: of six series of surveys, five and not all six rise clearly after good returns. The same error had stayed in Chapter 3. It is corrected there now.
- A wrong number: in Part 2 of the theory a list of negative values lies between -2.64 and -0.88, and not between -2.25 and -0.88. The signs and the argument stand.
- Eight sentences in plain words said more than the theorems beside them, or named a wrong power. They are corrected in Parts 1, 2, 4, 5 and 8 of the theory. The theorems are right. A wording in the proof of `dq:thm:exist` that went round in a circle is repaired, and conditions are named in four more places.
- *How long can a mistake last* (Section 11): in Taiwan prices that were too high fell more slowly under the ban on short sales of 2008. Prices that were too low were slowed as much, and no such ban hinders them. So the difference may come from the crisis and not from the ban.
- The figure of about 93 per cent from De la O and Myers (2021) has a standard error of 48 points. *Pay for risk, or a mistake?* and *Prices that move without a reason* now say so.
- *Who wins* (Section 6) credits Rochet and Vila with their condition: their insider also sees the orders of the others. *A billion investors* (Section 5) says that Gabaix (2011) showed his statement for the firms of an economy. *How investors err* (Section 9) says that the figures on which prices settle come from computer runs. *Markets side by side* gives the right date for an older paper.
- One stored table of a program, `verification/generators/v410_discrete_game/scripts-dx/out/gain.txt`, had an old first row. It is made again by the program beside it.

## v52.0, 25 December 2026, 17:56:37 UTC

Edition v52.0 is the first in which all fourteen chapters of the monograph are written as one text each: Chapters 12 and 14 are new, and Chapters 1, 2, 3, 5, 6, 7, 8, 10 and 11 have new versions. It has no new theorems.

- New version: Chapter 1, *Introduction* (23 pages). In Section 1.5.2 an error of fact is corrected: in five of six series of surveys, and not in all six, people expected higher returns after prices had risen (Greenwood and Shleifer, 2014). It names two more works by others that come near ours (Gârleanu and Pedersen, 2018, and De Grauwe and Grimaldi, 2004), gives more of the field's own terms, and says more fully what we add. The definition of a right price is the same.
- New version: Chapter 2, *The right price* (25 pages). One pointer has changed: how much of the fall of published rules was luck is told in Chapter 11. One condition is put exactly: a price above the most that a thing can ever pay is an error as long as a sure unit of money later is worth no more than one today. Earlier editions said it less exactly.
- New version: Chapter 3, *Seeing a wrong price* (23 pages). It now tells the case of a British government bond that was certain to do worse than a portfolio of other bonds while the returns of the two did not show it, and points to Chapter 12. It also says that what we found on the cost of correcting does not speak for our laws. A credit is corrected: a rule in Section 3.6.4 that was marked as ours had been printed by Kyle and Obizhaeva (draft of 2019).
- New version: Chapter 5, *How prices go wrong* (24 pages). The first page now says what the chapter adds: an order among the ways in which a price goes wrong, which is no finding, and a sum in a simple model. A model by others, in which traders go over to the rule that has paid better, is told. A false sentence is corrected in Section 5.4: earlier editions said that laboratory markets in which people follow the price strongly did not settle. The source shows this for its computer runs only (Anufriev and Hommes, version of 2009).
- New version: Chapter 6, *Why correction fails* (32 pages). The first page now says what the chapter adds and under which conditions. New are an American experiment on short selling, the exception that Milton Friedman himself named, and a model by others in which correction of a visible error stops. That correctors leave is no longer called open without its conditions. A condition is added in Section 6.3.2: that there is a highest bill for every stay that ends holds if no news arrives.
- New version: Chapter 7, *The size of the error* (32 pages). Its account of how an error answers to the cost of correcting it is new. By a rule that we had fixed beforehand, the only published figure we could read that touches hidden errors counts against us. The check of the curves in Figure 7.1 for larger jumps is now told, and it agrees only roughly.
- New version: Chapter 8, *How long errors last* (29 pages). The first page now says what the chapter adds, and that one prediction failed. How much of some well known gaps was an error is now called unknown where it is.
- New version: Chapter 10, *Winners and losers* (13 pages). Only a pointer has changed.
- New version: Chapter 11, *Learning* (19 pages). Two findings from laboratory markets are told more exactly. Where newcomers keep arriving, bubbles still became smaller, but more slowly (Xie and Zhang, 2016); earlier editions said, from a draft, that they were not significantly smaller. And what people learn in one market did not protect them in a harder one, though it seems to be the conditions more than the change that made the bubble high (Hussam and others, 2008).
- New text: Chapter 12, *Remedies* (22 pages). Which rules, contracts and penalties make prices less wrong, and how right should a price be? It orders the remedies that have been tried or proposed by what each does for the one who corrects a price. What we add is proved in models of hidden errors only and has not been tried on a market; we recommend no remedy.
- New text: Chapter 14, *Open questions* (21 pages). Seven questions that nobody has answered as far as we know, or that are open for us, with what an answer would need; four attempts to test our own theory; and ideas of ours that failed. It has no new result.
- An error of ours in editions v51.0 to v51.2: a paragraph at the head of Section 5.4 was missing from the PDF of Chapter 5. In the source it stood behind a comment sign. It is printed now, and a program looks for such places before each edition.
- One of our own predictions has fared worse than we said. Before looking up any figure we wrote down that the typical error grows with the cost of correcting it, with a power between 0 and 1. In the only published figure we could read that touches hidden errors, the American experiment with larger price steps from 2016, the power is -0.23, with a standard error of 0.11. By our own rule this counts against us. Earlier editions called the prediction neither confirmed nor refuted, and gave its range as 1/3 to 1, which held only for the episodes that we had chosen. It does not refute our laws, since no study gives the whole cost of correcting. Corrected in Chapters 3, 7 and 14, in *How wrong can a price be?* (Section 9), *Who wins* and *The record*.
- We said too widely that nobody knows whether the correction of a visible error can stop. Others have shown by simulation that it can, with a fixed number of traders (De Grauwe and Grimaldi, 2004). Open, as far as we know, is the case of correctors who look ahead, come and go freely and have a bill to cover. Corrected in Chapters 5, 6, 8 and 14, in *How wrong can a price be?* (Section 5), *Absurd prices* and *The record*.
- For a rule with a hard threshold at the point a = 0.15 the first computations left a sign open. A second program finds a small negative gap for the two rules that it tested. This is a numerical finding and no proof. It stands in Part 4 of the theory and in the one book, and the program is in `verification/generators/v520_threshold_015`.
- *Who wins* (Section 8) now says of the two figures on day traders in Taiwan which group each belongs to.
- *Markets side by side* told what a model of 2019, fitted to Italian shares, says of a tax on trades. It now adds that a later version, fitted to American shares, finds the opposite for most of them. Chapter 12 tells both.
- Chapter 13 now points to Chapters 12 and 14, which are there.
- The Introduction no longer says that the chapters are being written one at a time, since all are there.
- The front page of the repository, the contents and `llms.txt` now name the Introduction as the text to read first, as the site does.
- `HOW_IT_IS_CHECKED.md` now lists the prediction on the cost of correcting among those that were written down beforehand.

## v51.2, 25 December 2026, 16:41:04 UTC

Edition v51.2 has a new Introduction, four more chapters of the monograph, 9, 10, 11 and 13, each written as one text, and a new version of Chapter 4. It has no new theorems.

- New version: Chapter 1, *Introduction* (22 pages). It is written anew. It defines a right price, says how information gets into a price, tells hidden errors from visible ones, and lists what we add and what remains open. The first version stays in edition v51.1.
- New version: Chapter 3, *Seeing a wrong price* (22 pages). Only a pointer has changed: the evidence on how much of a published rule survives is now in Chapter 11.
- New version: Chapter 4, *What keeps prices right* (32 pages). The first page now says what the chapter adds and under which conditions, before it tells the answers of the field. Friedman's own exception is told. The sentence on what we add to the result of twice the capacity cost now says that it is an equality for many small correctors and a lower limit for all strategies.
- New version: Chapter 7, *The size of the error* (30 pages). Only a pointer has changed: the two betting markets are now treated in Chapter 13.
- New text: Chapter 9, *Fast moves without news* (15 pages). It sets out five readings of a sudden move for which no announcement is found, and says which of them is an error. It brings an ordering of the work of others and no new finding about sudden moves.
- New text: Chapter 10, *Winners and losers* (13 pages). It keeps the accounts of who gains and who pays when a price is wrong. We add, in models and where the price is right relative to public information, a limit on what all who know can earn together, on average and before costs. It has not been tested, and with published numbers the limit for contracts that pay one dollar or nothing rules out very little.
- New text: Chapter 11, *Learning* (18 pages). It asks whether errors get smaller over time and whether the same ones return. We add a way of reading the findings, which is no result (learning needs evidence, and evidence on a shared mistake comes slowly), and two statements about markets with no correctors.
- New text: Chapter 13, *Different markets* (10 pages, and 73 in its 9 parts). It stands as one text: a comparison and nine parts, from shares and houses to options and bets, each of which can be read alone. It sorts 66 published figures by what they show. By our count eight set two prices for the same payments side by side, so that at least one is wrong as far as the two claims are equal, and 48 show no error by themselves. It gives no ranking of the markets by their errors.
- Chapter 2 now points to Section 1.2.2 for the formula of the value, where it stands in the new Introduction.
- The list of contents of every chapter now shows sections only, so that the text begins on the first page.
- *The same thing at two prices* (Section 1) now says that the count of parent firms worth less than their share in another firm does not subtract the parent's own debts. So a parent may rightly be worth less.

## v51.1, 25 December 2026, 16:02:07 UTC

Edition v51.1 has two more chapters of the monograph, 2 and 3, each written as one text. It has no new theorems.

- New text: Chapter 2, *The right price* (25 pages). What it would mean for a price to be right, and why nobody can yet say how much of the movement of prices is pay for risk. For every account of ours in which a movement of prices is an error that fades, we found a second one with the same prices, in which it is the pay for risk that moves, and we say where the two part.
- New text: Chapter 3, *Seeing a wrong price* (23 pages). How a wrong price can be seen when the value is not known. It orders the evidence by what each kind assumes, and gives limits to what returns, prices and orders can show, each with its condition.
- New version: Chapter 7, *The size of the error* (31 pages). Its opening now says that we could not confirm our rule for size, and the caption of the table of ten cases says that the gap of the two betting markets is not settled as an error. No number has changed.
- Chapter 1, *Introduction*, is being rewritten. Its first version does not say what a right price is, or how information gets into prices, and an introduction to this subject has to. The front page does not recommend it for now; it stays where it is until the new text comes.
- The contents and the page of Chapter 7 now say that seven published cases could not tell our rule for size from a plainer one. They said ten, but three of the ten do not test it.
- One sentence in *Prices that move without a reason* (Section 9) claimed too much and is corrected. It said that every account in which a movement is an error has a twin in which it is a moving reward for risk. This is argued and not proved, and only for one price with nothing outside it seen. It does not hold for a gap between two claims on the same payments that the same people can freely hold.
- Two other older texts are changed in a few sentences. *A billion investors* (Section 2) now credits Robert Shiller (1984) and says that the step from many investors to a right price is the law of large numbers and no new mathematics. *Who wins, and what can be seen from outside* (Section 8) now gives, for day traders in Brazil, the figures that stand in the abstracts of the study.

## v51.0, 25 December 2026, 15:40:57 UTC

Edition v51.0 has new chapters of the monograph, each written as one text, and a new version of Chapter 4. It has no new theorems. New is one computation, which is not proved: Figure 7.1 in Chapter 7 shows how much of a hidden error one person alone leaves, by the part of the news that comes in jumps.

- New version: Chapter 4, *What keeps prices right* (32 pages). It has a new opening, which sets out what the field asks and its four rival answers. The model behind the main result is now written down in equations, and the results stand beside the earlier works nearest to them. Two elementary facts that were marked as ours are now marked as known, and the chapter says that the gap in the argument from many investors was seen before us, by Jack Treynor in 1987. What was called rent is now called capacity cost. No theorem of ours has changed.
- New text: Chapter 5, *How prices go wrong* (24 pages). It asks how mistakes become shared, how a price can go wrong with no mistake that is shared, and which way it is pushed. Little of it is new, and it says where each piece comes from. Many works are cited from their abstracts, and each mark says so.
- New text: Chapter 6, *Why correction fails* (30 pages). It goes through the ways in which correction fails, for errors that everybody can see and for errors that only some can see. Our strongest results in it are about the second kind, and they are proved in models. Whether correction of an error that everybody can see can stop by itself is open.
- New text: Chapter 7, *The size of the error* (31 pages). It gives exact sizes of the error in models, and says that none of them tells how large a real error will be. It also prints the rule for size that we tried: seven published cases could not tell it from a plainer rule, and none of the ten cases tested it for hidden errors.
- New text: Chapter 8, *How long errors last* (28 pages). It keeps the life of an error apart from its size, because the same change can make an error smaller and let it last longer. It has a theory for one kind of visible mistake, proved for a simplified equation. One prediction of that theory was held against figures on closed-end funds and was refuted.
- Chapter 1, *Introduction*, is being rewritten. Its first version does not say what a right price is, or how information gets into prices, and an introduction to this subject has to. The front page does not recommend it for now; it stays where it is until the new text comes.
- Earlier sources are now credited in three older texts. *How wrong can a price be?* (Section 1) names Jack Treynor (1987), who saw before us that the argument from many investors rests on an unproved premise, and Robert Shiller (1984). *A billion investors* (Section 11) names Shiller (1984). *Results kept from the workshop* (Section 7) says that it was known before us that the amount of noise can leave the error as it is, and names Grossman and Stiglitz (1980) and Dávila and Parlatore (2021) beside Kyle (1985).
- The title pages of the chapters now call the monograph by its name, *The Price of Being Right*.

## v50.1, 25 December 2026, 15:06:14 UTC

Edition v50.1 corrects what we said about our own formula for the size of an error, one figure that we had taken from a draft, and one limit that we had stated too widely. It has no new results.

- The formula for the size of an error (*How wrong can a price be?*, Section 9.6; *Who wins?*, Section 14). We had held it against ten published cases and called it a failure. Three of the ten should not have been counted: for them we used the formula for hidden errors, but their published sizes were found by means of public information, and a hidden error cannot be found in that way if the required return is as assumed. So none of the ten cases tests the formula for hidden errors, and it is not confirmed. The seven other cases test the formula for visible errors. It came within a factor of three in five of them and the naive cost rule in four, which is too little to tell the two apart, and it gives no reliable size. The tables and the old scores stand as they were printed.
- For the same reason *When correction stops* (Section 7) and *The record* no longer say that published figures speak against our split of hidden errors between the whole market and single shares. The split is untested too.
- The same section on the formula now prints the form that was used for one of its rows, says how costs that are paid once were counted, gives the inputs of two rows, and says that two rows are in points and not in per cent.
- *A billion investors*, Section 12: how alike people's trades are is an upper limit on how alike their mistakes are only for mistakes that show in trades as they arise. About a mistake that people have long held in common it says nothing. Earlier editions left this condition out.
- *How investors err*: the range for how far one dollar put into the American stock market moves its value came from a draft of 2020. The version of June 2021 (NBER Working Paper 28967) has 3.5 to 8, not 3.5 to 9. In our example prices then rise by 1.7 to 3.9 per cent, not 1.7 to 4.4. On the figure that compares two different people the rise is about 5 to 12 per cent, not 5 to 14, and 9 to 20 after the correction for error in the answers, not 9 to 23.
- *A billion investors* (Sections 3 and 13) and Chapter 4, *What keeps prices right*: Hong and Page (2004) no longer stands as a source for what we say about averages of guesses. That article is about groups of people who solve problems. The source is now Krogh and Vedelsby (1995), and the sentences say exactly which error is meant.
- An earlier source was found, and it is now credited in both texts: Jack Treynor (1987).
- Chapter 1, the page of Chapter 7 and the abstracts of *How wrong can a price be?* and *Who wins?* say the same about the formula as the corrected sections.
- New version: Chapter 4, *What keeps prices right* (28 pages). It now says what a right price is: right relative to stated information, and to a discount for time and for risk. It uses the terms of the field by name. In Section 4.3.13 it now says that the cost of holding comes on top of the return that people require anyway; without that, the lower limit of 90.3 would be a right price and no error. It also says plainly that the shared mistake and the hidden error are two problems in two models, and it lists the background works that it names. It now credits Jack Treynor, who wrote in 1987 that market efficiency is a premise and not a conclusion, and that shared errors do not cancel. No theorem, table or number has changed.
- Chapter 1, *Introduction*, is being rewritten. Its first version does not say what a right price is, or how information gets into prices, and an introduction to this subject has to. The front page does not recommend it for now; it stays where it is until the new text comes.

## v50.0, 25 December 2026, 14:15:44 UTC

Edition v50.0 puts the repository in a new order. It has no new results, and the words of the older texts are those of v49.1, apart from title pages and from addresses of files that two texts print.

### The new order, and why

Until now the folders showed how the work had grown: a text to start with, eight companion works, a shelf of reviews, a book in nine parts, two more volumes. The same subject stood in several places, and a reader could not tell where to begin. Now the repository is arranged by the question it asks.

- `monograph/` is for readers. Its fourteen chapters follow the life of a wrong price: what a right price would be, what keeps prices right, how they go wrong, why they are not corrected, how large the error gets, how long it lasts, who pays, and what helps. The page of each chapter says what is known from others, what we add, what is open, and how good the texts behind it are today.
- `proofs/` has the full proofs: the book in nine parts, the core text, the new results, the appendices, and the parts checked by Lean.
- `verification/` stays where it was: the record of checks, and the programs behind the computed steps.
- `findings/` has results that came up on the way and do not answer the question.
- `releases/` has a note for each edition, the change log, the registers of claims and the evaluations of old editions.

Two chapters are written as one text each: *Introduction* (Chapter 1, 19 pages: the aim, why the question matters, and the answers in short) and *What keeps prices right* (Chapter 4, 26 pages). Each has been read once by another AI than its writer, and by no human referee. The other twelve chapters are not written yet: the page of each is a list of what to read, section by section, in the older texts. Those texts stand unchanged under the chapters.

New pages: `monograph/README.md` (the contents), a page for each chapter and market, `monograph/QUESTIONS.md` (from 33 questions to a short answer and the place to read), `STRUCTURE.md` (how the repository is arranged) and `CONTRIBUTING.md` (how to take part). The front page is shorter; its opening text is the same.

### What moved

| Until v49.1 | Since v50.0 |
|---|---|
| `how-wrong/`: the text to start with and seven of its companion works, the record | under the chapters of `monograph/`, each in the folder `background/` of its chapter |
| `how-wrong/`: the appendices; its small Lean project | `proofs/from-the-works/`; `proofs/lean-from-the-works/` |
| `how-wrong/`: *Results kept from the workshop* | `findings/from-the-works/` |
| `what-others-have-found/`: fifteen reviews | under the chapters of `monograph/`, in `background/` |
| `monograph/`: the book, its parts, the core text, the new results | `proofs/` |
| `lean/`, `LEAN_PROSE_BRIDGE.md` | `proofs/` |
| `release-notes/`, `reviews/`, `CHANGELOG.md`, registers of claims | `releases/` |

1,020 files have a new place. The names of the PDFs are the same as before. `releases/README.md` has the old and the new place of every text, and `releases/OLD_ADDRESSES.md` of every old folder.

### Which links break

- A link to a file or folder of the main branch under an old address leads nowhere now. This holds for links to single PDFs in `how-wrong/`, `what-others-have-found/` and `monograph/`, and for links to `lean/`, `reviews/`, `release-notes/`, `CHANGELOG.md`, `LEAN_PROSE_BRIDGE.md` and the registers of claims.
- Links to a release, to a DOI and to the pages of the web site still work. The archived editions keep their files under the old addresses.
- On the web site, the address that the book had until v48.0 now shows a page that leads to the present file, and an address that does not exist shows a page that leads on.
- The book prints addresses that begin with `lean/`. They now begin with `proofs/lean/`. The same holds for the registers of claims and for `proofs/LEAN_PROSE_BRIDGE.md`.
- Records of the ledger keep the addresses of their time. A table leads from them to the present files, so no text has to be checked again only because it moved.

## v49.1, 25 December 2026, 13:18:42 UTC

Edition v49.1 corrects what was wrong in public: figures and two statements in five reviews, and figures in *How wrong can a price be?* and in the companion work *Who wins, and what can be seen from outside*. In five more reviews sources were compared with later or printed versions. There is also one new review.

### What was wrong

We had taken figures from drafts and working papers. The printed articles, or the authors' last versions, have other figures. We have now compared those whose later version we could open; the lists of sources say which works are still known to us only from a draft. Most of the changes are small and no conclusion of a review turns round, but two statements were wrong (heavy trading as a sign of a crash, and which signs still count once it is allowed for that eleven were tried), and the evidence on such signs is somewhat stronger than we said.

| Where | We said, up to v49.0 | Right |
|---|---|---|
| *Absurd prices*: which signs separate the sharp rises that ended in a crash from the others, once it is allowed for that eleven signs were tried | three do; share issuance and the price-to-earnings ratio do not; only acceleration passes the strictest test | six do, share issuance and the price-to-earnings ratio among them; on the strictest test the article says three in one place and only acceleration in another |
| *Pay for risk, or a mistake?*: heavy trading as a sign of a crash | it helps to tell which rises crash | it does not, by the article's own tables, although its abstract names it |
| *Absurd prices*: how far the opinion of investors follows past returns and the price level (Gallup survey) | 41.8 and 13.0 | 89.2 and 26.0 |
| *Absurd prices*: returns after the largest rises of American industries (125 and 150 per cent) | -5 and -10 per cent in the next year, -17 and -13 over two years, from the working paper | not wrong for the working paper, but the article prints them only net of the riskless rate or of the market: net of the riskless rate -11 and -17, and -30 and -28; only the -17 is clearly different from zero |
| *Absurd prices*: what the authors say of very large rises | their finding of no low return "must be substantially tempered" | it "must be tempered", and the evidence is marginal |
| *How investors err*: how much more return people expect after a rise of 20 per cent | about 2.1 points | about 1.8 points, by the authors' own sum (their printed coefficients give about 2.0) |
| *How wrong can a price be?*, Chapter 3, and *How investors err*: how strongly a rise feeds itself (it runs away at 1), if three tenths of the market follow and if all do | 0.05 and 0.17; by differences between people 0.16 and 0.5, or 0.27 and 0.89 after a correction | 0.04 and 0.15; 0.14 and 0.45, or 0.23 and 0.76 |
| The same two texts: the highest of these figures, with a multiplier of 9 | 1.6 | 1.4 |
| *Absurd prices*: the range of these figures | 0.05 to 0.9 | 0.04 to 0.75 |
| *How wrong can a price be?*, Chapter 8, *Who wins, and what can be seen from outside* and *Do markets learn?*: people in Taiwan who traded within the day | about 360,000 a year | about 450,000 a year |
| The first two of these texts: how many of them gained in a year | about 13 per cent, without saying of whom | about 20 per cent of those who traded more than a small sum |
| All three texts: how many could be expected to gain again | about 1,000 | between 1,000 and 4,000, depending on the commission assumed; still fewer than one in a hundred |
| *Do markets learn?*: what the best 500 of them gained and the losers of the year before lost, in hundredths of a per cent a day | 28.1 and 34.2 | 37.9 and 28.9 at the lowest commission; at the highest the best 500 gained 24.1 |
| *Prices that move without a reason*: the safe rate in a well-known model | 1 per cent | 0.94 per cent |

In *Absurd prices* the measures of clearness (t-statistics) changed too: in the table of signs by at most 0.3, for the survey from 11.7 and 3.4 to 13.1 and 4.1. *Markets side by side* now says that a test on 272 areas stands in the draft of January 2022 and is gone from that of October. *Do markets learn?* now says that the end of the slow reaction to earnings news holds when the surprise is measured against analysts' forecasts; measured against the earnings of a year before, a drift of two to five days remains in the smallest firms.

### What else is in it

New, in `what-others-have-found/`:

- *Why do exchange rates move?* (15 pages) asks what a currency could be worth, whether rates can be forecast, why currencies with high interest paid so well, who moves a rate and who corrects it, and when a rate was plainly wrong; the clearest cases are promised rates that ended.

The shelf now holds fifteen reviews, 360 pages in all, and its guide leads from 33 questions. They hold no new results of ours.

Reviews that changed:

- *Pay for risk, or a mistake?* (41 pages): heavy trading is no longer named among the signs that tell which rises crash, and the returns after the largest rises are named as returns above the riskless rate.
- *How investors err* (25 pages, was 26): the figures on what people expect after a rise, and the sums made from them, follow the printed article.
- *The same thing at two prices* (24 pages): the printed versions of two studies, on the mood of small investors and on discounts of bitcoin, were compared, and the notes on what was read say so.
- *Absurd prices* (28 pages): the returns after large rises, the signs of a crash and the survey figures follow the printed articles, and a laboratory result on two causes together is told with its uncertainty.
- *Prices that move without a reason* (27 pages, was 26): three sources were compared with the printed articles; one figure changed.
- *Whose money corrects a price?* (30 pages): one source was compared with the manuscript that the journal accepted.
- *Markets side by side* (45 pages, was 44): four sources were compared with later or printed versions, and the review says that one test it tells is gone from the later draft.
- *What is a coin worth?* (17 pages): its main source on returns and discounts is now named as the printed review article, with the authors' own estimates marked as theirs.
- *What is a barrel worth?* (18 pages): a study of how long price shocks last was read and is told, and so is the court's opinion on silver in 1980, which we had not been able to open; the jury's verdict itself we did not read.
- *Do markets learn?* (19 pages): the figures on day traders in Taiwan follow the authors' later version, and the passage on earnings news now gives a limit from the study itself, of which more was read.

Corrected in our own works: *How wrong can a price be?* (Chapters 3 and 8 and the last section), *Who wins, and what can be seen from outside* and *A billion investors* (one reference).

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

## v49.0, 25 December 2026, 12:57:11 UTC

Edition v49.0 has four new reviews, one extended and four corrected on the shelf *What others have found*. The shelf now holds fourteen reviews, 344 pages in all. They hold no new results of ours. In our own works only title pages, file names and the number of reviews changed.

New, in `what-others-have-found/`:

- *What is a coin worth?* (17 pages) asks what could give a crypto coin a value, what moves its price, where a value is known from outside, who trades and who pushes prices, and whether one can tell a wrong level; for large coins it finds that the answer depends on what one is willing to assume.
- *What is a barrel worth?* (18 pages) asks what sets the price of a good that can be stored and used, what a futures price holds, whether index money pushed prices up, and what is known of silver in 1980, oil below zero in 2020 and nickel in 2022.
- *Can an option be too dear?* (14 pages) holds option prices against other prices, against what the options later paid and against what they should cost, and says what is known of the reasons.
- *Do bettors get the odds right?* (14 pages) holds the odds in betting and event markets against what happened, says where they are wrong in a steady direction, who loses and what keeps the error there, and draws a narrow lesson for shares.

Extended, in `what-others-have-found/`:

- *Pay for risk, or a mistake?* (41 pages, was 23) now sets out the main models in which nothing is wrong with the price, one of them worked through in numbers, puts the published tests for and against them side by side, and goes much further into tastes, pay for ease of selling and safety, and value that depends on the price.

Corrected:

- *Prices that move without a reason*: the review now says what West's test of excess movement takes together (correct prices, a constant required return, no bubble) and what his rough check of a return that varies can and cannot show. Two sources that were cited but missing from its list are now there.
- *Absurd prices*: two sources that were cited but missing from its list are now there.
- *Whose money corrects a price?*: two articles that had been read in part or whole in a draft were looked up in print. The statement on the returns of known patterns now says that they are measured beyond comparable shares, that very small and very cheap shares are left out, and that the fee is per year.
- *Markets side by side*: one sentence and one table row on index money and the price of oil were added, with their source.
- *Pay for risk, or a mistake?*: its abstract said that prices move far more than later payments justify. It now says that this holds if the return people ask for never changed.
- The first page of the shelf, the README, `llms.txt` and the site page said that four works were still missing from the lists of sources. All lists are complete now, and the build checks it.
- The same pages said that in each review at least three sources were read whole or in their main text. With the new reviews the number that holds for all is two.
- The front page, `llms.txt` and the page on method said that long runs in `verification/generators/v400_fc_bifurcation/` were still being repeated. The repeat is finished, and the paragraph, now in `verification/README.md`, says what came out.

New names and a shorter front page:

- The PDFs have no version in their names any more. The edition is the number of the whole package, and each title page says in which edition its text last changed, except those of the book and its nine parts, which still name `v41.0`. The release notes stand in `release-notes/`, and `release-notes/README.md` has a table of old and new names.
- Links in older editions to PDFs on the main branch lead nowhere after the change. The archived editions keep their files, and the table gives the new names.
- The front page is short. What stood there is now in the README of the folder it belongs to. Its figures, and those on the first page of the site and on the page on method, are computed by a program, and `make verify-docs` fails if one is out of date.
- The front page and the site no longer give a number of agent-hours, because the number for the work up to `v40.1` cannot be computed again. Runs and tokens are given instead.

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

## v48.0, 25 December 2026, 12:06:09 UTC

Edition v48.0 has two reviews extended on the shelf *What others have found*, and one sentence about the shelf corrected. The shelf still holds ten reviews, 263 pages in all. They hold no new results of ours. The book and our own works are as in v47.0.

Extended, in the folder `what-others-have-found/`:

- *Absurd prices* (28 pages, was 24) now explains when a price can stand above value although nobody errs, with a worked example, the conditions that rule it out, and the tests, none of which settles whether such a bubble was there.
- *Markets side by side* (44 pages, was 28) now treats houses, bonds, prices made wrong on purpose and policy for whole markets at length: what each study measured, on which sample, and what speaks against it; most of the evidence on houses is American and from one cycle, and the evidence that a rule brought a price nearer to its value is thin.

Corrected:

- The first page of the shelf, the README, `llms.txt` and the site page said that the main sources of each review, "two to eight of them", were read from first page to last. That was out of date already in `v47.0`: *How investors err* then had more such sources, and some main sources of other reviews were read only in part. The pages now give a number that holds for all ten reviews and point to the list of sources at the end of each.

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

## v47.0, 25 December 2026, 11:54:05 UTC

Edition v47.0 has two reviews extended on the shelf *What others have found*. The shelf still holds ten reviews, 243 pages in all. They hold no new results of ours. The book and our own works are as in v46.0.

Extended, in the folder `what-others-have-found/`:

- *How investors err* (26 pages, was 23) now treats attention and overconfidence at length: two published models, worked through with small numbers, show how a price moves too little when investors give a report little attention and too far when they trust their own information too much; the measurements that support this stand beside those that speak against it, among them the dispute over reports published on a Friday; for overconfidence, the effect on prices rests mainly on models.
- *Whose money corrects a price?* (30 pages, was 26) now explains why managers who are measured against an index buy part of it whatever its price: a published model, worked through with small numbers, shows how this raises the price and lowers what the buyer earns later; shares that changed index fit both, and government bonds whose weight in an index was reset by rule fit the first, over a few days; what the growth of index funds has done to the level of a whole market we did not find measured.

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

## v46.0, 25 December 2026, 11:39:18 UTC

Edition v46.0 extends two reviews on the shelf *What others have found* and corrects other texts. The shelf still holds ten reviews, now 236 pages in all. They hold no new results of ours.

Extended, in the folder `what-others-have-found/`:

- *Whose money corrects a price?* (26 pages, was 23) now explains what it costs to bet on a fall: a published model, worked through with small numbers, shows how the fee for borrowing a share, the shares lent and the price can be set together; two other explanations and three tests stand beside it, one of them an experiment in which lending out more shares lowered the fee but did not reliably change the price; what sets the fee remains open.
- *Markets side by side* (28 pages, was 24) now treats borrowed money as a cause of rising prices at length: a published model, worked through with small numbers, shows why it matters what lender and buyer disagree about; studies of houses, of shares in China, of London in 1720 and of New York in 1929 stand beside it; easier lending can raise prices, but how much of a whole boom it made is disputed, and whether the higher price was wrong these studies do not measure.

False as printed, now corrected:

- Core text, the paragraph on what "complete" means. It called open whether the ceiling of Law IV can be reached for every kind of news given in advance. Theorem CC.30 of the same text shows that it cannot always: if the value jumps between two levels at equal rates and the public sees only the flow, the ceiling is far from reached at small errors. The theorems stand.

Also corrected:

- Book, Part 8, the reduction behind Certificate 8.25. The last sentence, on what still rests on the program, left out a premise that the same passage names: a gap of relative size about 10 to the power of minus 48 in one test, which no proof closes.
- *How wrong can a price be?*, Chapter 3: a multiplier of 9 was called the largest we found. It is not. It is a high figure that we chose for a sum.
- *The same thing at two prices*: the gap of Palm and 3Com was at least 43 per cent of the price of the Palm shares, and not at least 44. The sum gives 43.6.
- *Prices that move without a reason*, two places: one of two figures side by side is not adjusted for risk, and a study that was compared with another covers 1985 to 2015. The text now says both.
- *How investors err*, the section on our own theory: it now says where the multiplier of 9 in our sum comes from. It is one standard error above a published estimate of 7.1, and nobody's estimate.

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

## v45.0, 25 December 2026, 11:21:00 UTC

Edition v45.0 adds three reviews to the shelf *What others have found*, which now holds ten, 229 pages in all. The first page of the shelf leads from 28 questions to the review and the section that answer them; eight of the questions are new.
The reviews hold no new results of ours. The main sources of each review, two to eight of them, were read from first page to last, mostly without their online appendices. The other works were read at the passages that carry the claims, and some only in an abstract or a summary. Many works, main ones too, were read in a draft. Every figure was looked up at its place in the source, except a few that we know only from a summary or from an earlier check. AI wrote the reviews and other AI readers checked them. No human referee has examined them.

New, in the folder `what-others-have-found/`:

- *Whose money corrects a price?* (23 pages): Who can act on a wrong price, and what stops them?
- *Markets side by side* (24 pages): How do ten kinds of markets differ in their errors?
- *Do markets learn?* (19 pages): Who leaves, who learns, and do prices get better?

False as printed, now corrected. No theorem rests on either:

- Book, Numerical result 5.156 (i). The table belongs to a mean state that starts from minus the cosine that was printed. With the start as printed, five of its six columns have the wrong sign. The figures in the table stay; the text now names the start that was computed.
- Book, Numerical result 5.154. The same sign was missing in the sentence on the coefficient for r = 1.

Also corrected:

- Book, Numerical result 5.156 (ii). Three errors (0.083, 0.063 and 0.046) belonged to another scheme than the one of the table. For the scheme of the table they are 0.108, 0.075 and 0.052. Numerical result 5.154 now says what a reader needs to rebuild the scheme.
- Book, three sentences on the change of sign of the net effect said that no analytic mechanism is known, and a fourth that its dependence on k was not computed. The book itself has an exact criterion (Proposition 4.122) and the dependence on k (Proposition 4.121). The sentences now point there.
- Book, Lemma 8.96: one step of the proof used a bound that depends on more than the constants named in the lemma. The lemma is right, and the step now uses the right bound.
- *How wrong can a price be?*, Chapter 4: among the shares that were dearest to borrow the highest fee was 79 per cent a year. The text gave 55, which is an example in the source and not the highest.
- Comments in four Lean files: a power of ten, a rounded bound, a lemma that is not there and a corollary that exists for scalars only. No Lean statement or proof has changed.
- Credits in the book to Budish, Cramton and Shim (2015), Paul (1993), Duncan (1970) and Kadota, Zakai and Ziv (1971), of which Paul and Kadota, Zakai and Ziv were read as abstracts only, and a few small wordings.

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

## v44.0, 25 December 2026, 11:00:39 UTC

Edition v44.0 adds a shelf of its own, *What others have found*: seven reviews of published work on prices that stay wrong, 163 pages in all, with a first page that leads from twenty questions to the review and the section that answer them.
The reviews hold no new results of ours. The main sources of each review, two to eight of them, were read from first page to last, mostly without their online appendices. The other works were read at the passages that carry the claims, and some only in an abstract or a summary. Many works, main ones too, were read in a draft. Every figure was looked up at its place in the source, except a few that we know only from a summary or from an earlier check. AI wrote the reviews and other AI readers checked them. No human referee has examined them.

The seven, in the folder `what-others-have-found/`:

- *Pay for risk, or a mistake?* (23 pages): When may a price be called wrong?
- *How investors err* (23 pages): Which way, and how far, are people wrong?
- *How a story moves a price* (19 pages): How does a mistake come to be shared?
- *What trading does to a price* (24 pages): How far does buying move a price, and does it stay?
- *The same thing at two prices* (24 pages): Where can an error be seen without doubt, and what closes it?
- *Absurd prices* (24 pages): How do the largest errors begin, stay and end?
- *Prices that move without a reason* (26 pages): How much movement has no known cause?

Also new: a page on why this work is published continuously, how to cite something that moves, and what this way of publishing does not solve: [Open science](https://sebthedoc.github.io/the-price-of-being-right/open-science.html).

The licence file now names the folders `how-wrong/` and `what-others-have-found/`: their texts are under CC BY 4.0, which requires that the author is named, and their scripts are under Apache 2.0 like the other code.

Corrected:

- *How wrong can a price be?*: ten changes after a comparison with the seven reviews. Five sentences said more than we can carry, and one named too few of our results. The border beyond which correction stops is proved for hidden errors only, and nothing carries it to an absurd price that lives on mistaken followers. For Palm one usual excuse is missing and not every one. And a push below the border stops growing, but fades only if something pulls the price back.
  Section 10 now names three things that our theory is silent on: why prices move so much, how much of a price is pay for risk, and large orders. It also says which of our results hold for visible errors, and that none of them says how long a given one will last. *A billion investors* has one of these changes too.
- Book, Part 5, the introduction of the section on waiting and the existence of equilibria, item (e). One sentence in words was false as printed: it gave two of the three conditions of Theorem 5.184. The third is that the mass which is not at the ends lies near enough to the midpoint. The theorem is right.
- Book, Proposition 4.49, on certificates that use the variance alone. A clause on random posteriors was unclear, and false in the reading of its own proof: with a term for the randomness of the variance the best value can be larger than the value at zero rent, and can even be infinite.
  The conclusion stands, that this method gives nothing better than the known bound. The statement and the proof now say this.
- *Results kept from the workshop*, before Theorem 3.18: a remark in brackets was true, but the reason given for it was false. It has a new reason. The theorem and its corollary stand. In another section the sentence that announces a proof now names what the proof uses.
- Book, the table of Numerical result 2.234: four last digits (0.2131, 0.1457, 0.0994 and 0.0677, printed as 0.2130, 0.1456, 0.0993 and 0.0676).
- Book, Numerical result 6.22: two examples now name their parameters, and one figure is 0.0626 and not 0.062.
- Sentences on the work of others, found when we read their sources again. *How wrong can a price be?* and *A billion investors* now say that a result of Cochrane (2011) is about the whole market. *A billion investors* now reports the mixed third measure in the study of surveys by Greenwood and Shleifer (2014).
  *When correction stops* now gives the conditions under which Kozak, Nagel and Santosh (2018) show that large errors sit along common factors. *Who wins* now says which traders two figures on day traders are about, and names the draft in which we found them (2017; it said 2011).
  Five sentences now name the 2019 draft of Kyle and Obizhaeva and not their article of 2016, and two sentences no longer lean on Ma (2019) and Yan (2008) for what these do not say.
  *The record* no longer says that published patterns lose about half of their gain whether the evidence was weak or strong. It now gives what each of three studies shows.

What has been read and when, and, where it was recorded, by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger).

## v43.0, 25 December 2026, 10:21:31 UTC

Edition v43.0 is a large edition. It adds two works beside the six that stand with *How wrong can a price be?*, and it corrects nine numbered statements and four sentences in words that were false as printed.
Six of the statements lacked a condition on what the public may know at the start, among them the short form of Law II in the core text. The full theorem of that law in the book has the conditions.

New works:

- *How long can a mistake last that everybody sees?* (59 pages) is about gaps that the public can compute and that nobody is forced to close, when the mistake behind them fades by itself. More money for correction
  makes such a gap smaller or leaves it as it is, but it can also make it close more slowly. Which of the two happens to the speed depends on what holds the correctors back, their risk or a limit on borrowing. The work also has a case in which nobody comes to
  correct a visible error: when correctors must pay all the time, also while there is no gap, and the bill is above a ceiling. A prediction that was fixed beforehand failed in data on closed-end funds, and the main result has not been tested.
- *Results kept from the workshop* (77 pages) holds finished results that no published text had, or only in part: 60 statements with proofs and 14 computed ones. It is a place to look things up and not a text to read from
  the first page to the last. It claims nothing in it to be new. Among other things it proves the step on which an earlier bound in Part 8 of the book rests, and a sum of causes to which *Hard to beat and still wrong* refers.

Their numbered statements, each with its evidence, are in the new register `how-wrong/claims_works.json`.

False as printed, and corrected:

- Core text, Theorem CC.2, the short form of Law II for one Gaussian value. It let the public know something at the start and did not limit what. If the public is told the path of the value in advance, the error is zero without any trading, and the
  theorem said that it is not. If it is told the path of the noise, the flow can show it the value. The full theorem in the book (Theorem 1.145) has the conditions, and the law stands. The short form now says that the noise must be independent also of what the public knows at the
  start, and that nobody knows later news. Its proof now treats a public that knows something at the start. Theorem CA.2 takes over the words of this theorem and is repaired with it. A condition on news in the conventions now covers the public too.
- Core text, Theorem CC.6, Law II for news with a diffusive part. It lacked the same condition on the noise. Its longer version, Theorem CE.4, has another setting and is not concerned.
- Book, Corollary 2.38(1), on the costs at which exactly one insider enters when signals differ. "If and only if" was false when the cost equals the profit of an entrant, who is then indifferent. Such costs are now left out.
- Book, Proposition 2.16, a test by which a profile of trading rules is recognised as an equilibrium when signals differ. Its conditions let through a profile that is no equilibrium, and for a true equilibrium
  they allowed a wrong value of a deviation. Two conditions are now stronger. The results that use the test meet them, and none of them falls.
- Core text, Theorem C2.2, on the most that trading can earn at a given error, and New results, Theorem N5.10(ii), Theorem N23.1 and Corollary N23.2. All four let the public know something at the start and did not limit what.
  If the public is told a part of the noise in advance, less noise is left for it, and a trader can hold the same error and earn more than the statement allows. What the public knows at the start must tell nothing about the noise and help nobody to foresee the news.
  The core text now says this once for all its sections, in its conventions, and the two sections of the new results say it where they describe their markets.
- Four sentences in words; the theorems that they report are right. The core text, on several traders, spoke of all news that can jump, where the theorem has news with stationary independent increments. *How wrong can a price be?*, Section 2, gave the charge as 2k per unit, where the theorem has the square root of 2k,
  and said that a third of the initial variance remains when a secret comes out on a random day. That holds if the chance that it comes out is the same at every moment as long as it has not come out, and if those who enter do not decide by lot; the record had the sentence on the day too.
  *Who wins*, Section 5, said that there is a least amount that orders must tell the public. That holds if the public sees nothing but the flow of orders.
- New results, Theorem N20.3(i), on a trader who minds risk. It said that in every solution of the first-order condition but one she earns less than zero. That is false: without a pull to the mean,
  with the other quantities equal to 1 and a risk aversion of 8, a second solution earns 1/6. The conclusion stands, that there is only one stationary linear equilibrium. The theorem now gives the right reason, and the proof, which had been silent on this, has it too.
  The half sentence is the same in v41.1 to v42.2.

Also corrected:

- *A billion investors*, the floor under the error of a crowd with a shared mistake (Theorem 5.2). The theorem is right as printed. It assumes that the price moves in proportion to the demand that nobody absorbs, and the short versions of it did not say so.
  A new Lemma 5.3 says what is left without this: the floor holds for every crowd exactly if later units move the price no less than earlier ones, and otherwise in the limit of many small holders.
  The text also says now that the lower bound, too, needs fixed amounts of money and demand that is linear in the mistake.
- *Who wins, and what can be seen from outside*, the table of how long pushes last. The figures 7.5, 4.1 and 1.1 per cent for shares added to the S&P 500 are the gain at its peak, in one version of the source, and not the effect in each decade. The table says so now and gives the
  figures of a later draft.
- The book, on Certificate 8.22: the step from the market to the program for the lower bound 0.0048387 now has a written proof (*Results kept from the workshop*, Proposition 15.1), and it is no longer in the list of open problems. The number itself still rests on the program.
- *How wrong can a price be?*, *Hard to beat and still wrong* and the record: sentences that the new works had made out of date. No theorem here reaches a visible error that lives on mistaken followers. That is still the largest hole.
- Book, Chapter 2, on signals that differ: three proofs had missing steps, which are now written out (Theorems 2.29 and 2.41, Proposition 2.18), and a bound was added in a fourth (Proposition 2.32). The statements are unchanged.
- Book, conditions that were missing in the words of a statement: Theorem 4.172, Proposition 4.183 and Proposition 4.118. A step was added to the proof of Theorem 8.34, and two assumptions of the plan for a test on data are worded more exactly.
- New results, the setting of Theorem N22.3: the condition on the noise was too strong as worded, since it excluded every trader who reacts to past trades. The theorem and its proof are unchanged.
- Book, Proposition 2.40 and Remark 5.46: each now names the conditions of the proposition that it uses.
- Book, after Theorem 2.273: the explanation in words named the wrong condition. The theorem is right.
- Conditions that the proofs use and the words did not have; nobody has shown that the wider wording is false. In the core text, two sentences on a proportional charge now say that the news is Gaussian, and Theorem CC.21 (Theorem N6.5 in the new results) names the start from which an equilibrium exists.
  In *When correction stops* and *Who wins*, the condition that nobody foresees the news now covers the public in its formula too. In *How wrong can a price be?*, Section 4, news in independent steps now has a law that does not change over time.
- Book, Part 4: the tenth decimal of one computed constant (1.0866895759, printed as 1.0866895757).
- Two unclear wordings, in the book (trading in the example with a fixed value is free) and in *Who wins* (a theorem on learning needs more conditions than a normal value).

The new works and the corrections were written by AI and read by other AI readers. What has been read, when and by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger). No human referee has examined the work.

## v42.2, 25 December 2026, 09:33:23 UTC

Edition v42.2 is a small edition. It corrects a theorem of the core text and a proposition of *What helps* that were false as printed, and a few smaller things.

The theorem. Theorem C9.1 of the core text is about traders who must first learn the value and then trade on it. Both of its parts were
false as printed, each for a missing condition. The words are the same in v41.2, v42.0 and v42.1.

- Part (ii) speaks of "a steady stream of data of constant precision". It did not say that the precision must not be drawn by lot at the start.
  An example: the value reverts at the rate 1. With chance 1/2 the traders learn at the rate 1 and their orders tell the public as much; otherwise both
  rates are 0.001. The share of the variance that reaches the price is 0.125, and the theorem allowed at most 0.111 for these mean rates. For a
  precision that is one fixed number it holds.
- Part (i) says that it holds "for any way of learning". Its section did not say that the traders must not learn news before it comes
  (Section C1 says it for the market in general). If they can, they may send a coded summary ahead. In an example the error is 0.28, and the theorem said that it is at least 0.51.

The full version was right. It stands in New results (Theorem N17.3 and Corollary N17.1), with both conditions and the proofs, and in the
appendix of the core text (Theorem CC.49 and Corollary CC.50). The short version in Section C9 of the core text had lost them, and so had short repeats in other works (below). No result is withdrawn.

*What helps*, Proposition 7.1, was also false as printed. It needs an income that is not negative, and it did not say that the orders are those of
the only trader or of all correctors together. Appendix E of *How wrong can a price be?* has the first condition since v42.1.

Also corrected:

- Core text, the list of laws: the sentence on Law III said more than its theorem. That exactly one trader enters needs, besides the conditions that were there, that entry is seen by all and not random.
- Core text, Theorem C3.1 and the setting of the results on the total cost, with the same setting in New results: the noise must be independent of the value and of what
  the trader knows, both taken together. The old words could be read as two separate conditions, which are not enough. The same words were made plain in two more settings.
- Core text, Law III (Theorem CC.3): the proof now names the step that shows that three or more do not enter, and the date is said to be independent of the value.
- *What helps*, Theorems 9.1 and 9.2: the belief from which the market starts is now named. One number in the example is 0.608 and not 0.609.
- *Hard to beat and still wrong* (Section 11) and *How wrong can a price be?* (chapter 4) repeat the theorem on learning in short. They now name the conditions that were missing there.
- The record, the opening of its open questions: where several kinds of people are named who could settle a question, the text before does not always say whether one of them is enough. The old
  sentence said that it does. A short entry on learning now names the condition on the precision.
- *How wrong can a price be?*, chapter 4: one large corrector leaves less "than many small ones" if the fear of risk is strong; the comparison was missing. Appendix B: neither the amount
  of capacity nor who rents it may be drawn by lot; the second was not said.
- New results, on knowing the value ahead: the text now says that the bounds for news in steps at known dates are not proved there.
- *A billion investors*, on index funds: the text now says what the answer leaves out. A published estimate finds that passive investing has made the
  demand for single shares less elastic.

The faults were found by AI readers who had not written the texts, and the words of most corrections are theirs. What has been read, when and by which AI, is in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger). No human referee has examined the work.

## v42.1, 25 December 2026, 08:59:41 UTC

Edition v42.1 holds corrections to v42.0, one new proposition with its proof, and two short proofs on capacity drawn by lot. No result is withdrawn.

What was missing. Many statements speak of an amount of trading capacity that is fixed in advance, for good. They did
not say that the amount must not be drawn by lot at the start. A lot is also "fixed for good", and with it these
statements fail. An example: news is Gaussian, noise and news have the strength 1, the value reverts at the rate 1/2, and
twice the rent is 0.8. The error 0.8 was said to cost at least 0.447. Rent with chance 0.4, then hold the error at 0.5,
and otherwise rent nothing: the mean error is again 0.8, and the mean bill is 0.358.

These 15 statements were false in v42.0 as worded. Each now says "not drawn by lot":

- *How wrong can a price be?*, appendix B: Theorem B.2(iii), the last sentence of Proposition B.5(i), Proposition B.6(ii).
- Core text: the sentence on renting in advance after the definition of the worth of an error, and step 0 of the ladder of the four laws.
- New results: Proposition N7.8(iii), Theorem N16.2(iii), Proposition N16.3, Proposition N16.6(i), Remark N29.2, Theorem N30.4(ii).
- The book and its Part 1: the sentence on the least cost of an order process where the contract decides which norm of the order is charged.
- *Hard to beat and still wrong*: the setting of Theorem 9.2. *Who wins, and what can be seen from outside*: Proposition 11.3. *When the terms change*: Theorem 4.2(i).

A second gap, in *When correction stops*. Its section on what the payers can be made to pay lets the public see reports besides the order flow. Lemma
2.4 and Theorems 3.1, 4.1 and 4.2 need a public that sees only the flow, and so do most of Proposition 3.2 and the part of
Theorem 5.2 that says that the bound can be earned. They did not say so, and as printed they were false. An example: with one unit of capacity,
volume and news, the rate 1/2, and a public report of rate 1, the error is 0.5 and the loss 0.5; the lemma gives 0.618 for the error. One sentence now
says what the public sees. Appendix F of *How wrong can a price be?* states these results with the right condition.

More statements that were false as printed, most of them for one missing condition:

- *How wrong can a price be?*, appendix A: if only the hopeful can hold, the price need not lie within the range of the holders' opinions. The old sentence said that it does.
- *A billion investors*, the remark before Theorem 7.2: it said that with a positive supply more correctors come. That at least as many come is shown if the shared mistake is zero on average; if it is not, fewer may come. The theorem stands.
- *When the terms change*, Proposition 3.4 (rent in advance) needs a stationary error, or a lease for good that starts at the first date. The last sentence of Proposition 3.3 needs such a lease.
  The remark after Proposition 4.1 needs a public that starts with a normal belief.
- *Hard to beat and still wrong*, introduction: the floor for divided knowledge is proved for parts of normal news with one rate of return, and it grows in proportion to the number of parts only if the parts are equal
  (Section 7 said so without this condition too). Its setting did not say that the noise is independent of the private coins and of what the public knows at the start.
- *When the terms change*, introduction: the error under hire on demand is the one given there only if trading costs grow with the square of the order.
- *A billion investors*, Section 12: in the case given there, the share of money behind models at which the floor doubles exists only if the mistakes of two users of models are at least four times as correlated as those of two people.
- *Hard to beat and still wrong*, on few rivals: the formula for a sole corrector is exact and not "rougher" at a high rent, and many parts do not by themselves favour the single person.
- *Who wins, and what can be seen from outside*: the sentence after Proposition 3.4 on the least size of hidden orders, and the one that says that
  the simple rule takes in exactly the ceiling, need a public that learns from the flow alone.
- *Who wins, and what can be seen from outside*: the abstract and Section 11 said that one must know a range for the value to limit the error of a price from outside. Knowing how much the value can vary is enough, if the price is fair. The table of what follows took it as a sign of informed traders that price and orders move together; that needs a fair price.
- *What helps*, Proposition 8.5: a trader who must pay a share of her gains corrects only if the share stays below a limit (0.955 in an example with a rent of
  0.001); above it nobody corrects. The same limit was missing for a levy on capacity. Corollary 8.6: with few traders a share brings the best error only if the payers can bear the loss.
- *How wrong can a price be?*, Proposition E.3 (appendix E) needs a revenue that is not negative. Chapter 5 said that the public stops answering orders once nobody corrects; at the first
  border it does not, and those who trade have left. It also said that learning the number of correctors was computed for correctors who look ahead; it was not.
- The record: the answer on when nobody corrects at all, and two sentences on a market that must pay for truth, hold only if nothing outside shows the value;
  the error of one third needs a fact that comes out on a random day; and the record said of the present book what is true only of the arXiv version.

Not proved as worded, and now said with the missing assumption or left open: *A billion investors*, Proposition 11.4(c), Corollary 11.5 and Proposition 11.6
(correctors do not use what earlier prices and settlements show about the present error); *When the terms change*, the sentence on leases of a length
in between; the record, the sentence on a value that never returns to a mean.

In ten more places the statement is not shown without the condition for news that is not Gaussian, and we know no
counterexample. They have the same words now: five in the new results (Proposition N7.8(iv), Theorem
N11.3(iii), the answers at the start of the section on the total cost, and two readings of Law I), two in the book, two in
its Part 1 (the assumptions on capacity), and the terms of reference of *When the terms change*.

What stands. For Gaussian news with one rate of return and a price that is the best estimate, the floor of twice the rent
on the mean error holds with a lot too. The proof is in the new results, after Proposition N16.6.
A lot drawn in private is in the long run never better than the same lot drawn in public (also there).

Also corrected:

- New results, Proposition N16.6(i): "Nothing else is wasted" is now a statement about capacity that is one number.
- New results, on knowing the value ahead: the sentence "We do not know the greatest revenue with foresight" was out of date.
  For news that comes evenly in time there is no greatest revenue, and the effort grows without limit too. This is the added
  Proposition N31.13, with its proof.
  The sentence beside it on news in independent steps is right for normal steps and false for some others; it now says normal steps.
- New results, Theorem N29.1(iii): it no longer asks that the ceiling be finite, and the proof has the missing case.
- *How wrong can a price be?*, chapter 4, and the record: one corrector who counts her own effect on the price does not
  "mostly" leave a smaller error than many small ones. She does if the fear of risk is strong; if it is weak she leaves a larger one (computed, not proved).
- The record: an old sentence on markets with a buyer of all parts was still there after its correction elsewhere; the
  sentence that explains who could take a question up had lost its middle; and it no longer calls a question on capped orders wholly open.
- Appendix B: exact equilibria with rent and a finite number of traders were listed as not shown. For the quadratic cost, rent in advance and
  free entry at every scale there is none in which finitely many traders, at least one, rent and do not lose together (*When the terms change*, Proposition 3.3).
- *When correction stops*, Proposition 2.3: a condition was missing. The orders of each payer, and not only their
  sum, must tell nothing to somebody who knows the value.
- *When correction stops*, small numbers: three upper bounds were rounded down (0.52, 0.27 and 0.08 are now 0.53, 0.28 and 0.083), a limit
  is 0.2115 and not 0.2114, and a sentence on when small correctors get below a small error now says that they must hold almost nothing together.
- Said too widely or too narrowly, and now with the case for which it is shown: paying a trader for accuracy (chapter 6), two sentences in appendix B on which errors are possible,
  one in chapter 2 on the same, one in chapter 4 on the best linear rule, one in appendix F on a single corrector, the abstracts of *What helps* and *Hard to beat and still wrong*, a sentence on the last day in *When the terms change*, the table at the end of *When correction stops*, and, in the record, twice the rent under free entry with fear of risk.
- The book, its nine parts: the sheet of assumptions says that noise is independent of what the traders learn other than from the flow.
- Smaller: a condition for a simulation (*A billion investors*), five numbers in the check program of appendix D, one number in its table (0.50 and not 0.51, also in *A billion investors*), a word in a proof and a definition
  (*Hard to beat and still wrong*, appendix C), 1.162 is 1.163 in the table of the two-state game (book), the words on one credit and on Law I in the introductions of Parts 4 and 1,
  the start in the proof of Proposition N31.13, and, in Section 10 of *A billion investors*, the effect of money that comes into the market: the range of 3 to 8 per cent was credited to the wrong source and is gone, and the text says that the size is debated.
- *Hard to beat and still wrong*, on the sum of errors: it pointed to a proof that is not printed anywhere. It now says so.

The 25 places and the words for them come from one AI reader. The added proposition and the proof for lots were each read by an AI reader that had not
written them. Most of the other corrections come from AI readers who went through the repaired statements and the running text. Which of the changed places have had a reading by a reader that did not write them is said in the
[verification ledger](https://github.com/sebthedoc/the-price-of-being-right/tree/main/verification/ledger). No human referee has examined them.

## v42.0, 25 December 2026, 07:17:17 UTC

Added, in `how-wrong/`:

- A text of 71 pages, *How wrong can a price be?*: why a price can become absurd, what keeps it there, and what
  brings it back. It is the place to start.
- Its appendices, 43 pages, with full statements and proofs: when the mistakes of a crowd cancel and when they do
  not; open competition among those who correct; knowledge held in parts; two conversions of published data into
  a measure of how alike mistakes are; what a corrector is paid; and when correction stops.
- A claims register of the text (`how-wrong/claims.json`: known, ours, argued, open).
- Check scripts with their expected output, among them one that redoes the data conversions of the appendices from
  the published tables and the public forecaster file.
- Six companion works and a record (sources and check scripts in `how-wrong/works/`):

  - [*A billion investors*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/a-billion-investors-v42.0.pdf), 88 pages: many investors do not make a price
    right, because what they get wrong together stays in it.
  - [*Hard to beat and still wrong*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/hard-to-beat-and-still-wrong-v42.0.pdf), 57 pages: a model in which each
    trader knows a part; each is nearly level with the price, and the price is far from what they know together.
  - [*When correction stops*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/when-correction-stops-v42.0.pdf), 84 pages: how the pay for putting prices
    right can fail, for errors that the public cannot see.
  - [*What helps*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/what-helps-v42.0.pdf), 37 pages: who pays whom for bringing a wrong price back, and
    remedies that work against themselves.
  - [*Who wins, and what can be seen from outside*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/who-wins-v42.0.pdf), 47 pages: limits on gains, and what
    prices and orders can and cannot show about the error.
  - [*When the terms change*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/when-the-terms-change-v42.0.pdf), 75 pages: what is left of a price's error when those who correct it pay for their means on other terms than a rent committed in advance.
  - [*The record*](https://github.com/sebthedoc/the-price-of-being-right/blob/v42.0/how-wrong/the-record-v42.0.pdf), 62 pages: cases with numbers and sources, open questions, and
    ideas that were found false, empty or already known.

Second AI readers have read the companion works and the record in parts; not every statement in them has had a second
reading, and they have no claims register. No human referee has examined them.

No formula in the text foretells how large an error will be. We tried one, and it failed. The proofs were written and checked by AI systems under the direction of the author, who is responsible for
the text. In the text of 71 pages and its appendices, each was checked by a reader other than its own author except one short proof, which is marked; a few steps also with the proof checker Lean.
No human referee has examined them. Where the text says that something was not found in print, it means: not found
in the works that we could read.

Corrected in the book and in its Part 4 (Section 4.15): at a = 0.15 the computations do not determine the sign
of the gap between the threshold rules and F_c(k/3); the introduction of the section and `claims_v410.json` said
that the gap is negative there. No result number or page number changes.

Corrected in the new results (the paragraph after the proposition on short foresight): the revenue of at least
1.5 c_0 for news in equal steps, known one period ahead, holds at every error of at least 1.875 times the variance
of one step. The old sentence named no error, and for errors below a tenth of a step it is false.

Corrected in the book, its Part 1, the core text and the new results (capacity rented in advance). The floor of twice the rent
on the pricing error holds when one amount of capacity is rented for all time. It is not enough that the amounts are
fixed in advance: with a public timetable of capacity, fixed beforehand, the floor is gone (Theorem 4.29 of the book).
Two sentences of the core text and three statements of the new results were false as worded; other places now say the
same condition in full. No theorem of the book changes.

Corrected in the new results (two statements on noise of random size). Proposition N28.1(iv) asked that the size of
the noise be independent of the outcome, of the noise increments and of the private records. That is not enough: with a
public random draw the size can follow the price, and the gain can reach 0.5 S against the stated 0.399 S. The size must
also be independent of all public signals other than the order flow and the size itself. Proposition N32.5(iv) had a
related gap and now asks that the public record hold only the flow and the noise size. The cases of a noise size fixed in
advance or capped are unchanged. `claims_v412.json` carries the same corrected statements.

Corrected in the new results (information through links): two published statements that were false as worded.
First, the formula for the links. The theorem and its table of cases asked separately that the coins of the observers
and the public starting record be independent of the noises, and that the noises be independent of the signal and of the
coins. Read one by one, these conditions allow the value to be told to the public at an effort as small as one likes. They
must hold for coins, starting record, signal and noises taken together. Second, the corollary of the theorem: it fails
when somebody who sees the same data without trading stands on the public's side, and it now excludes that. The bound of
the theorem stands, and so do the two uses of the corollary in the table. A third line of that table, on bills for research and capacity, named the corollary
as a ground it does not use; the line now says what those results rest on. No theorem on bills or discovery changes.

Also now worded "taken together" (new results, and the reference page that the book and every part print): where a coin,
another public signal, a noise size or the noise was said to be independent of several things.

arXiv ([arXiv:2612.40434](https://arxiv.org/abs/2612.40434), v1, 24 December 2026) holds Edition v40.1, 769 pages.
Later editions, and this one, are on GitHub and Zenodo, not on arXiv.

Known errors of arXiv v1 (Edition v40.1) include:

- it says that the gap between the threshold rules and F_c(k/3) is negative for a <= 0.15; at a = 0.15 the
  computations do not determine the sign (corrected here);
- it prints the bounds 0.01752 and 0.00849, replaced by 0.024 and 0.026 in v41.0 (see the v41.0 entry below, with the
  other corrections made after v40.1).

Also repaired: a `make filters` target that builds the compiled
filters of the check programs; `analyse_balance.py` runs without an argument; four missing rows added to the saved
output `verify_law4_reg.out`.

Also repaired: `make verify-cert525-full` stopped at once on macOS when the path of `PYTHON` was long; it now calls
`verification/generators/cert5_25/run_tile.sh` for each tile. The check of Certificate 8.23 (run by `make verify-certs`)
printed `NOT_CERTIFIED_AS_SHIPPED` for the amplitude band [0.8e-11, 1.2e-11] without saying that nothing is claimed
there. The book says it: the certificate holds on [1.5e-13, 2.5e-13] only. The printed lines now say so. No claim and no
number changes.

Apart from these, unchanged: the book, its parts, the core text of 90 pages and the 219 pages of new results.

## v41.2, 24 December 2026, 21:18:18 UTC

This edition has 1317 + 90 + 219 pages: the complete book of 1317 pages (unchanged since v41.0, also in nine parts), a core text of 90 pages with its proof files, and 219 pages of new results.

Added since v41.1:

- A core text of 90 pages, the place to start: the main line of the theory, with the files that hold its proofs.
- How much rivalry destroys of the price's accuracy, and other noise, several channels and several assets.
- Discovery paid by the nat of information, and learners, also one who knows what the price will do.
- Markets where the value is seen later, and a sharp score under a proportional charge.
- One inequality behind several of the laws, its region and when it is exact, noise with caps, and what a delay is worth.
- The proofs are in the texts and each was checked by an AI reader that had not written it. This is not human peer review, and none of these results is checked in Lean. Some proofs are computer-assisted: that of Theorem N11.6, and those of the cube-root constants in the core text (Corollary CH.9 and Theorems CH.11 to CH.13, cited as CC.17 and CC.41). Two tables are evaluated in exact rational arithmetic. Propositions N5.7, N5.8(iii) and N11.7 use a constant from Theorem N11.6.
- A register (`claims_v412.json`) and check programs (`verification/generators/v412_*`).

## v41.1, 24 December 2026, 20:49:32 UTC

The book and its nine parts are unchanged. Added:

- A separate text of new results with full proofs (`monograph/new-results/the-price-of-being-right-v41.1-new-results.pdf`, 147 pages):
  - A lone trader with Gaussian news: one concave problem in the error path gives what every equilibrium earns and which error it leaves.
  - The price of accuracy, the payment of a sponsor, and the total cost of a right price.
  - For a trader **with commitment**, the accounts of all convex scores describe exactly what can be attained, for finite chains and for Gaussian news. This is not a statement about equilibrium.
  - An exact equilibrium of several traders with lasting news, and how many enter when correcting must be paid.
  - Traders who must learn, the price path read from outside, the error with a quadratic cost, and traders who bear risk.
- The proofs are in the text and each was checked by an AI reader that had not written it. This is not human peer review, and none of these results is checked in Lean. One proof, of Theorem N11.6, is computer-assisted.
- A register of its statements (`claims_v411.json`) and check programs (`verification/generators/v411_*`).

Wording repaired: two sentences of the README, the notes of the continuous-integration workflow, the description of the Lean build, a comment in `lean/lakefile.lean`.

## v41.0 (Ledger M, N, O), 24 December 2026, 20:14:44 UTC

New results:

- Round trips with one insider (Section 3.16): there are no profitable round trips on any transition solution with one insider either. With `N >= 2` from `v40.0`, a symmetric linear Markov equilibrium with trade exists for every number of insiders exactly when the survival-weighted no-trade gap exceeds `2k` (`np:cor:exist`).
- Uniqueness of the transition solution and of the symmetric linear Markov equilibrium (`uq:cor:all`), computer-assisted for two and three insiders at a given cost parameter and for two or more insiders at a given rent. A computer-assisted proof that the gap certificate (G1) is violated on one solution (`gc:thm:main`).
- Law II: the exact noise floor for several assets through a causal converse (`cc:thm:lawtwo`), the effort law for two-state news (`ej:thm:two`), and prices against quantities (`pq:cor:main`).
- The capacity game: waiting identity and evasive equilibria, explicit equilibria for a static fundamental, existence in discrete time with public signals, an equilibrium for a two-state fundamental without a ceiling, equilibria and approximate equilibria with a ceiling, the value guaranteed against every price rule, the order `F/ln(1/F)` of the least error, the cube-root law `V ~ (k V_0^2)^{1/3}` for equilibria (computer-assisted), and an approximate Gaussian equilibrium for small rent. An exact equilibrium for a stationary Gaussian fundamental with capacity on demand is open.
- News that jumps (`jl:thm:main`): with one informed trader, capacity on demand and news with stationary independent increments, finite variance and jumps, the long-run error of every equilibrium stays above a positive level as the rent tends to zero, for a given law of the jumps. For existence see the next items. For finite chains such a floor is also new in this edition (`ns:thm:floor`).
- Existence under a ceiling, general (`sg:thm:exist`, `sg:thm:back`): a game in which one informed player with a private moving state acts on a noisy public record has an equilibrium if the record may be split, and the original game then has approximate equilibria of every accuracy, with exact Bayesian beliefs and no public device. Exact equilibria of the original game are open.
- News that jumps, under a ceiling (`je:thm:main`): with mean reversion, square integrable jumps, and a continuous part or infinitely many jumps in finite time, approximate equilibria exist under every ceiling on the order rate, for an initial law with a bounded density with respect to the stationary law. Payoffs are averages over a finite horizon, or discounted if the large jumps have an exponential moment. If the charge is small, the view long and the ceiling not too low, the error of every sufficiently accurate one is above a number that depends on neither the charge nor the ceiling. Exact equilibria of the ordinary game are open. So are approximate ones without a ceiling, and under a ceiling for long-run averages, without mean reversion, and for finitely many jumps in finite time with no continuous part.
- Two models of what traders do under a cap and under a charge, with constant price impact assumed (`tp:sec`); no test against data.
- Orders of finite variation: no stationary solution with finite order rates in the small-rent limit problem (`dz:thm:none`); a singular order can be hidden completely (`fv:thm:hide`); an exact equilibrium with a proportional charge for a Brownian fundamental, random announcement or discounting and a uniform initial error of the matching half-width, with no uniqueness claimed (`fe:thm:eq`); the profit and error bounds hold without order rates (`vf:thm:main`, computer-assisted); part of the learning law survives (`ls:thm:main`, `ls:thm:var`), the entropy half does not (`ls:thm:free`). Existence for the stationary Gaussian fundamental with capacity on demand is open.
- A common frontier for Laws I, II and IV, learning inequalities (known in substance), five principles behind the four laws, and competition weights in Law III.
- Three Lean 4 modules (`lean/v410_cores/`): no profitable round trips for two or more insiders when the value coefficients `A_t` are bounded, and existence of transition paths, and a discrete-time information identity. 136 modules in total.

Gaps and wording of earlier editions repaired:

- Statements about "stationary equilibria" of the capacity game with capacity on demand (`ef:thm:centred`(iii), `ef:thm:pos`, `ef:cor:reduce`): the class is empty because the public record starts at time zero. They are now stated for long-run averages of every equilibrium, and `ef:cor:linear` covers every equilibrium of the game from time zero and stationary profiles with initial public information.
- Round trips for two or more insiders (`mru:thm:N2`) at `a = 0` with positive innovations: the text did not show that price impact is bounded. The bound is now proved (`np:lem:gamma`).
- The step from equilibrium to a solution of the transition system, missing in `v40.0`, is supplied (`np:prop:conv`).
- `be:prop:weak`: analyticity is claimed on `(0, infinity)` only. The proposition is unchanged.
- `mr:thm:radii`: the arithmetic is now described as binary64 with rounding errors bounded a priori, and the table is updated.
- The header of the Lean module `EndToEndDiscreteMarket` described a market game that the module does not contain. Headers and docstrings of three modules are corrected; no code changed.
- Register: `FAMA-H054` recorded no Lean module although `JacobiLotCornerCore` covers it.

### Division into nine parts

- The book is divided into nine parts and a record (ledger, Lean chapter, satellite results, open problems). No result is removed. Each part can be read alone; the complete book is Parts 1 to 9 in order, followed by the record.
- Results are numbered by part, with the same number in a part and in the complete book. Numbers of earlier builds of this edition have changed.
- Each part ends with its own evidence section, generated from the claims register. The full ledger is in the record.

### Results added with the division

- With two or more informed traders whose rivals react at once, approximate equilibria put almost no limit on the long-run error (6.23 (`jc:thm:main`), 6.27 (`jc:thm:any`), 6.28 (`jc:thm:silent`)). N >= 2 traders who see the same news and the flow send orders of finite variation, which may jump. For every k > 0 and epsilon > 0 there is an epsilon-equilibrium for long-run averages with exact Bayesian prices and an error as small as one likes (a >= 0, any square integrable martingale news with bounded variance rate), and, for a > 0 and symmetric Levy news, a symmetric one whose long-run error is within epsilon of any chosen value between 0 and the variance of the value. Not claimed: No exact equilibrium with news that jumps is shown to exist; No prediction of the error: the statements are about what epsilon-equilibria allow; Nothing for rivals who react with a delay (see the delay record); Nothing for orders with rates and no jumps.
- With two or more traders, a lasting error needs payoffs at risk, and smooth Markov rates give no equilibrium without a charge (6.33 (`jc:thm:disc`), 6.34 (`jc:cor:disc`), 6.30 (`jc:thm:markov`)). With discounting at rate r, in every epsilon-equilibrium whose moments are finite the discounted excess of the error over the charge is bounded by epsilon and the standard deviation of each trader's discounted payoff, in the form of Theorem jc:thm:disc. With two states, k = 0 and N >= 2 there is no smooth Markov equilibrium; for N >= 3 and a small charge there is none of a stated shape near q = 1/2. Not claimed: The bound does not exclude a large error sustained by sharing a positive surplus; Nonexistence only within smooth Markov rates; Nonexistence with news that arrives once and linear strategies is due to Back, Cao and Willard (2000).
- A floor for jumps with random rates, and for continuous news with varying volatility under a condition (6.18 (`jo:thm:jumps`), 6.19 (`jo:prop:up`), 6.20 (`jo:thm:vol`)). One trader. For news with a Gaussian part and jumps whose predictable intensity satisfies the two conditions of jo:thm:jumps, the long-run error of every equilibrium with a small charge and a price rule square integrable on Brownian paths stays above a positive level. For continuous news with a stationary volatility independent of the driving Brownian motion the same holds if the criterion g(tau) > E vartheta_0 is met for some tau, in particular for a = 0 and a volatility that varies, for a rough volatility, and for a two-level volatility that switches fast enough. Not claimed: Existence of an equilibrium is not claimed; If the condition fails for every block length it is not known whether the error vanishes; The threshold for a two-level volatility belongs to one strategy and is not sharp.
- The limit and lower bounds for the error with jump news (6.11 (`jv:thm:two`), 6.12 (`jv:thm:count`), 6.14 (`jv:prop:scale`)). For the two-state game the error of every sequence of equilibria with vanishing charge tends to 0.38552 of the variance. For news made of Poisson jumps every equilibrium with a small charge has an error at least a universal constant times min(d^2, V_0); with a Gaussian part, rare jumps of several sizes or jumps of finite entropy there are bounds of the order of the squared jump with constants that depend on the shape only. Not claimed: The universal constants are not computed; The limit is for two states only; No claim that equilibria exist for the profiles that are not equilibria.
- With rivals who react with a delay a bounded push gives a floor only for approximate equilibria and large enough charges (6.36 (`jd:thm:floor`), 6.37 (`jd:prop:none`), 6.39 (`jd:prop:push`)). Two states, N traders, periods, constant rates within a period. If from the start of every period no trader gains more than epsilon, the total push is bounded and the error stays above a positive level, for charges small in N; no period profile is an exact equilibrium, and for fixed epsilon the assumption fails for very small charges. In the symmetric game with constant rates there are epsilon-equilibria, with epsilon tending to zero with the charge, whose error tends to zero; epsilon is small against what one trader can earn and not against what the traders earn. Not claimed: Not a floor for exact equilibria: there is no period equilibrium with constant rates; Not a floor in the limit of a vanishing charge; The approximate equilibria of the symmetric game leave deviators more than the traders earn; Nothing for strategies that depend on the age of the news.
- The gain of a watched agent is bounded by the public error, beyond markets and Gaussian news (7.2 (`wa:prop:block`), 7.9 (`wa:thm:diff`), 7.4 (`wk:thm:main`)). An agent moves a noisy record and earns x f - varkappa |x| with f = g(theta) - o. If public information alone is not worth acting on (the fairness condition) and the noise does not know the news (W), then under (D1) to (D3) the gain is at most a constant in d times the public error times a logarithm (wa:thm:diff), and for a finite Markov chain it is bounded through the entropy of the chain (wk:thm:main); for two states with equal rates, fair terms o = g_hat and a charge below the jump of g the leading constant sqrt 2 is best possible. Not claimed: Without the fairness condition the bounds are false; Secrets that react to the noise are excluded; No statement about equilibria.
- The orders of the bound are attained when the noise is independent of the secret, the terms equal the public estimate and the public sees only the record, and there is none in general for a gain that jumps if the public may see more than the actions (7.10 (`wa:thm:sharp`), 7.6 (`wa:thm:chainsharp`), 7.7 (`wa:cor:small`)). For a one-dimensional mean-reverting Gaussian secret and a uniformly continuous g with oscillation above the charge the least error at gain F is of the order F / ln(1/F); at or below the charge no action gains. For an irreducible chain with a direct transition that changes g by more than the charge it is of the order F^2 / ln(1/F); if every transition changes g by at most h/8 the error is at least of the order F^(4/3) ln(1/F)^(-2/3). For a gain that jumps at a threshold of a reflected Brownian secret there is no bound in general: an action with a fixed gain leaves an arbitrarily small error for a suitable public filtration. Not claimed: The failure example uses a public filtration larger than the flow; whether the bound fails when the public sees the flow alone is open; Constants depend on the chain and on g.
- For a one-dimensional mean-reverting Gaussian value, the cube-root constant holds for profiles with controlled tails, centred or not (5.96 (`xc:thm:main`), 5.92 (`xc:cor:rigid`), 5.97 (`xc:cor:heavy`)). In the units of Law IV, for profiles whose conditional moments of the reference error satisfy limsup <y^{2n}> <= K_n L^{2n} with sum K_n^(-1/(2n)) infinite, forecasting part of the orders does not lower the constant to leading order: equilibria and o(u c_0)-equilibria of this class have error (1 + o(1)) (2 k V_0^2 / 3)^(1/3) and loss (1 + o(1)) (3/2)(2k/(3 V_0))^(1/3). Not claimed: Nothing for equilibria without the tail condition; That equilibria of the game belong to the class is not shown; No equilibrium of this game is known to exist.
- A weaker condition on the public belief gives the same constant (5.101 (`xt:thm:reduce`), 5.103 (`xt:lem:second`), 5.107 (`xt:prop:local`)). The constant of the previous record holds for every bulk rigid family, a condition on bounded functions of the error only that controlled tails imply. Near the uniform law a gain over the constant is of second order. Not claimed: Nothing without bulk rigidity or closeness to the uniform law; It is not shown that equilibria are bulk rigid.
- One continuous symmetric equilibrium when each insider gives the profits of the others nearly full weight (2.178 (`gu:thm:near`), 2.180 (`gu:prop:criterion`)). There is epsilon_0 > 0 such that for every real n in [1, 1 + epsilon_0] the only solution of the first-order equation is linear; hence there is c* < 1, independent of N, such that for every N >= 2 and cross-holding weight c in [c*, 1] the one-period Gaussian game has exactly one continuous symmetric equilibrium, the linear one. Not claimed: Independent insiders (c = 0) are not reached; The width epsilon_0 is not computed; Nothing about asymmetric or discontinuous equilibria.
- A discrete-time information identity checked in Lean (R.13 (`lean:sec:identity`)). In discrete time, with i.i.d. N(0, v) noise independent of all private information theta, for every strategy that reads theta and earlier noise, is jointly measurable and has square integrable orders: the mutual information between theta and the flow before date N, plus the expected divergences of the public predictive laws of the flow from N(public forecast, v), equals the sum of the mean squared surprises divided by 2v. The public record is the flow alone. It is a discrete form of Duncan's identity. Not claimed: No novelty: it is Duncan's identity in discrete time; No limit to continuous time; No value, news or pricing error: the entropy half of the learning law is not formalised.

### Correction of a computer-assisted proof

In the computer-assisted proof of the two-dimensional continuum theorem (Law IV) the program dropped a factor in the two bounds next to the contact point; the printed bounds 0.01752 and 0.00849 are replaced by 0.024 and 0.026, both still below the required 1, the corrected program passes with no undecided cell, and the theorem, which also has an analytic proof, is unchanged. The two wrong numbers were printed in every public edition from v34.0 to v40.1.

### Classification and Lean

- 26 statements whose proof rests on computer arithmetic are now recorded as computer-assisted: 8.23 (`vt:st:23`), 8.24 (`vt:st:24`), 8.25 (`vt:st:25`), 8.139 (`r23:n:num`), 2.145 (`mr:thm:radii`), 2.43 (`bl:thm:local-unique`), 2.114 (`cs:thm:cs`), 2.118 (`cs:thm:ident`), 2.119 (`cs:thm:filter`), 2.123 (`cs:cor:tick`), 2.82 (`he:prop:dev`), 2.287 (`cb:thm:count`), 4.201 (`cb:cor:deflation`), 4.128 (`ts:cor:change`), 5.47 (`vc:prop:two`), 6.2 (`jl:cor:levy`), 6.29 (`jc:cor:when`), 1.119 (`ol:cor:convex`), 1.120 (`ol:cor:iff`), 5.25 (`ve:prop:ext`), 5.140 (`vf:prop:jumps`), the four results of Part 1 named in the LaTeX fragment and the two-dimensional continuum theorem (Law IV). The public register of v40.1 listed those four and 2.82 (`he:prop:dev`) as proved in prose. No statement changes.
- One Lean module is added, `InformationIdentity` (863 lines). The Lean tree has 75,918 lines.

### Corrections to the public edition v40.1

Compared with the public edition v40.1, the following sentences of Parts 1 to 5, 8 and 9 were wrong or incomplete. No main theorem was false. One certificate is withdrawn.

#### False sentences.

- Withdrawn: the certificate that one nonlinear deviation of finite amplitude requires a sanction of at least 7.643677702, above the size 7.643619 calibrated on linear deviations (8.101 (`ha:cert:nonlin`), now a remark). The program combined the payoff of one deviation with the law of the audit record of another, which no admissible strategy has. For the linear component of the deviation named there the ratio is about 3.54 (floating point), so it does not show that a larger sanction is needed. Whether some nonlinear deviation of positive amplitude does is open. No theorem and no other certificate uses it.
- 8.47 (`sa:thm:residual`): the closing clause said that both bounds are attained without a penalty. Only the eigenvalue bound is, in the long-horizon limit; the logarithmic bound is strictly larger (0.277 against 0.104 at $v=0.20$). No other result used the clause.
- 8.90 (`ob:rem:ot`): the limit of the transport cost was given for $\lambda\to\infty$; it holds for $\lambda\to0$.
- 2.8 (`hf:rem:sharp`): that the argument gives no larger floor holds only for floors valid at every auction interval; at a fixed interval the same lemma gives more.
- The corollary DR1$'$: the hypotheses $N\ge2$, $s_2<S$, $0<\kappa<1$ and $k\to0$ were missing and are now stated.
- 4.54 (`la:thm:gauss`): the closing paragraph on optimality holds for stationary profiles; profiles that vary in time can have a smaller average variance. Item (i) needs $c>0$.
- 4.26 (`dy:lem:flow`): the equality needs $\beta\ge0$; the bound itself was right.
- 4.154 (`fr2:T:sharp`): one inequality in the proof was false and has been replaced; the limit at the largest cap is now proved. The theorem is unchanged, with equality at the two contact points added.
- The largest kinked cap was printed as $9.0164302059\ldots$; the digits are $9.0164302058\ldots$.
- The threshold for a floor of one third in the introduction to hidden entry was rounded the wrong way.
- 8.24 (`vt:st:24`) (8.25 (`vt:st:25`) inherits it): the certificate was stated for all causal linear deviations. It holds for stationary linear deviations that leave the law of the order flow unchanged; one that changes that law at first order can gain against the same sanction (at $v=0.20$ about 0.0034 if the trader follows the price path without the deviation and about 0.0005 with the realised price, floating point). The computed numbers are unchanged. The certified quantity is a stationary gain per unit of time in a window of length $H$, not the gain on $[0,H]$.
- 8.23 (`vt:st:23`): the printed bound $0.0109828038513762880$ was compared with a rounded constant; the valid value is $0.0109828038513762635$. The certificate shows that one nonlinear perturbation improves on one linear deviation with rounded parameters, not that linear deviations are never optimal. In v40.1 it rested on a stored slope whose program was not distributed. Its reduction is now written out in the last appendix chapter of Part 8, its slope and remainder bounds come from distributed programs, and the remainder verifier of v40.1 is no longer used.
- 2.219 (`n1:num:dp`): the relative gain of the best response for the uniform and Laplace laws is at most 1.1\%, not at most 1\% (the printed values give 1.02\%). The table is unchanged and no proof uses the figure.
- 8.24 (`vt:st:24`): the certificate holds only outside the box of half-width 0.001 around the recommended strategy. For the box, items 2 and 3 used recalibration equations that differ from the first-order conditions by terms of relative size $e^{-aH}$. With the recorded parameters the gradient at the recommended strategy is about $5\times10^{-20}$ instead of zero (floating point), so some deviation next to that strategy gains, by an amount of order $10^{-41}$. Items 1 and 4 and 8.25 (`vt:st:25`) are not affected.

#### Hypotheses, steps, wording and programs.

- 4.165 (`ca:thm:tele`): the setting now says what nonanticipating means and that the public may start with information about the value; without that start no stationary profile earns anything. The existence of the market that attains the constant is proved. The constant is unchanged, and the law now also covers long-run averages.
- 8.62 (`ml:lem:copy`) and the definition before 8.81 (`tk:thm:storage`): integrability and independence of the mark noise are stated.
- 8.87 (`ob:lem:shift`): ``on every path'' is now ``almost surely''.
- 8.42 (`sa:cor:dual`): the marginal value of the bond is defined where the value is differentiable.
- 2.75 (`md:thm:tail`): the uniform estimate behind the asymptotics is now proved; the statement is unchanged.
- DR0$'$(b), DR1(c), step 3 of DR6, 2.9 (`hf:prop:pool`), 2.185 (`dn:prop:reduction`), 8.65 (`ml:cor:prop`)(1) and 8.78 (`tk:thm:main`): a missing step in each proof is written out. The statements are unchanged (DR1 now fixes the convention at the thresholds).
- Continuum theorem of Part 1: the sentence that the existence of the storage function is confined to the listed parameter values is out of date. 4.154 (`fr2:T:sharp`) gives it for every $\theta\in[0,1)$, for kinked caps up to the sharp limit $\beta^\dagger(\theta)$.
- Wording is narrowed to what is proved, and no result is touched, in 4.49 (`la:prop:novar`), 4.57 (`gf:lem:ray`), 4.62 (`gf:thm:rigid`), 4.92 (`df:prop:fake`), 4.88 (`df:rem:missing`), 4.98 (`rc:rem:tau0`), 4.162 (`fr2:R:tail`), 8.43 (`sa:rem:attain`), 8.46 (`sa:rem:reading`), 8.57 (`sa:rem:obstruction`), 8.91 (`ob:rem:why`) and 8.16 (`vt:st:16`).
- Programs: the programs for the enclosures of the tick-size appendix, for the two count certificates and for the deflation corollary were not in the companion repository, although the text said that the first was; they are now included. The programs for the threshold-sign theorem, the count witness and the deflation corollary could end with exit code 0 after a failure. No number changed.
- Programs: the checker of the 800 tiles and two other programs could end with exit code 0 after a failure; they now fail. No number changed.

#### Further statements and numbers.

- News about other income is neutral under exponential utility only if it is jointly Gaussian with the forecast. The condition was missing, and a counterexample is now given.
- In the table of Law I, the row on signal-dependent variance said ``identity iff''. Only ``if'' is proved, and ``only if'' is false.
- For logarithmic buyers in the public norm (part (vi) of the theorem) the gain of a buyer is now named in the statement and used in the proof. The old proof used a fee formula that does not hold for weights that depend on the signal.
- The bound for a single execution price needs a risk tolerance that is measurable with respect to the buyer's own information. The condition was missing.
- The public covariance is the one common normalisation for discrete reports that always exists; it was called the unique admissible one.
- The factor 2.23 for power utility holds at stated parameters (risk aversion 5, correlation $-0.9$), not at a ``benchmark''. The comparison for prudent buyers holds to third order and with the third-moment quantity that the proof uses.
- In the noise floor with jumps, the moment condition is automatic if the second moment of the jump process is bounded on each finite interval. A finite moment at each date is not enough.
- That every inequality is tight without jumps holds for a scalar state in the stationary Gaussian regime, not for several assets in general. The bound for nonlinear order flow supposes unit observation noise, and the scalar filter result covers the initial laws and channels of its section.
- The summary of the entropy form of the noise floor now names the condition that the order rate has a finite mean square.
- Parts (E2) to (E4) of the joint budget theorem assume that the news variance exceeds $4ak$. Otherwise the largest charge they refer to is not defined and nobody enters.
- Linear Gaussian profiles do not in general satisfy the first batch bound with equality. They do if the aggregate order is proportional to the common gap.
- In the check of the joint theorem the residual is below $2\times10^{-13}$ (printed: $2\times10^{-14}$), and the profiles on which the bound and the identity were tested are now named. At the largest number of insiders the error is 1.775, not close to 2.
- The threshold for one insider in the round-trip section is between 0.43 and 0.45 at the edge of its range; it was said to tend to one half.
- The definition of a research desk now says that an insider sees the order flow but not the past noise orders separately. Without this the loss from a coarser reading in the two desk theorems would be too large.
- The gain from deviations falls by a factor of at least 8 per added state (printed: 10).
- Corrected digits: the ratios 1.187 and 1.320 (printed 1.188 and 1.321), the constants 2.26 and 2.76 (2.27 and 2.77), two entries of the table on the gap certificate ($-0.0049$ and $0.0043$, printed $-0.0050$ and $0.0042$), the range $-0.21$ to $0.11$ of the research part (printed ``reaching 0.07''). The ratio 1.037 is the minimum of one sample.
- In the tail-split bound for a Poisson pool the proof used an odd symmetry of the price that is not among the hypotheses. A proof without it is given; the bound is unchanged.
- The theorem on joint scaling now covers the boundary case $\alpha=2$, $c=c^*(N)$, $N\ge3$, which was missing.
- Lemma M asks that the noise draw is independent of the value, the history and the orders jointly.
- Four entries of the table of least entry probabilities are 0.07824, 0.00542, 0.00023 and 0.00013 (printed 0.07823, 0.00540, 0.00021, 0.00010; the old ones erred on the safe side).
- The certified values of the Poisson bound in the remark after the separation corollary are 0.98196338, 0.98270996, 0.98344192 and 0.88428590 (printed 0.98227248, 0.98299263, 0.98368560, 0.88517218, from a superseded program; all were true bounds).
- One-shot entry with a proportional cost: the upper bound 0.19308511 now has a printed certificate and a program; it was said that the distributed program covered it. The gain from deviation and the mean wedge at the printed rule are 0.0370 and 0.1097 (printed 0.036434 and 0.110340, which belong to another rule). The barrier is 0.19010768 (printed 0.19010769).
- The regular filter assumption is a theorem for bounded smooth and for linear drifts only with the conditions on the initial law, the tails and the price stated in the appendix, which the summaries left out. In particular $T^2(1+p^2)$ must be integrable in time, for the loading $T$ and the price $p$.
- A step in the regularity proof claimed continuity where only predictability holds; predictability is enough. Not every sigmoid response satisfies the decay condition; $\tanh$ and $\arctan$ do.
- With prices alone the number of insiders in the announcement market is determined, except in a short interval of the ratio of variances (between $1/2$ and 0.5304) where it is one or two; it was said that the number is only set identified.
- Under free entry the distance to collapse is measured in the charge per insider, $F_c-f$; the total charge $F_c-Nf$ was used.
- 9.10 (`id:prop:anchorpath`) is new: a reading of the value, even a noisy one, joined to the later prices identifies the whole error and leaves at most two values of its tradable part.
- Fund and contract diagnostics: the elasticity 0.5 is not rejected in two of the reference regressions; without an assumption on the unlinked rows none of the eight fee slopes has a determined sign (seven of eight belongs to the 5 to 95 per cent support); the loss difference is positive for the economics category; the broad-index comparison (34 trusts) applies the same matching rule to the broad index on the same 110 filings; it is not a subset of the 29 trusts matched to a style index, as was said.
- The analysis plan is no longer called pre-registered, since nothing has been registered. The rise of the error after an exit, the second leg of the first hypothesis and the fall of the error in thick markets need stated conditions; the verdict ``refuted'' excludes a rise of a stated size and not every rise; under the no-exit benchmark the plan refutes the prediction and not the benchmark; the constants of the target set are rounded up, not outward.
- In the solved equilibrium the cost inequality of Law I is within 1 to 19 per cent of equality; the printed range of 2 to 11 per cent is that of the pricing error above the value at which equality would hold.
- In the hierarchy of truncated games the gains fall by a factor of at least about 10 per step on the computed grid (printed: about 20).
- In the one-insider example the sufficient condition (G1) fails for gap variances from 284.3 to 8168 times the news variance (printed 285 to 7600). The earlier upper end was too low because it was read from a grid. The conclusion is the same.
- The program of the section on monotone comparison makes 49 checks and not 50; one compiled a document that is not distributed. Several programs of the joint budget sections reported failures but ended with exit code 0; they now end with 1. No failure was hidden by this.
- 5.15 (`ef:prop:reflect`) now states the condition $a>0$; for $a=0$ the solution is $L^2/3$ itself and does not lie inside the stated open interval.
- 5.13 (`ef:cor:memoryless`) now assumes $E|\varphi(e_t)|>0$, that is, that the rule trades with positive probability, in place of $\varphi$ not identically zero.
- 5.17 (`ef:num:filter`)(e): the value 2.138 is the maximum of $\Phi_{k/3}(V)/V$ at $a=1/4$; it was wrongly called the ray constant of the score envelope. The number is unchanged.
- 2.262 (`be:prop:weak`): the sign of the second-order coefficient rested on Gaussian quadrature in floating point and is now proved by hand. Statement and value are unchanged.
- Several sections said that the programs of their floating-point checks are in the companion repository. Those programs are not distributed, and the text now says so. No theorem rests on them; the constants 0.0502 and 12 of 2.246 (`bd:cor:frozenlaw`) do rest on floating-point quadrature, as its statement says.
- 8.23 (`vt:st:23`), 8.24 (`vt:st:24`) and 8.25 (`vt:st:25`): the reductions from the programs to the statements were not written out in v40.1; they are now proved in the last appendix chapter of Part 8. 8.24 (`vt:st:24`) is a new statement: at $v=0.20$ and for every window of length at least 100, a sanction calibrated for that length deters every stationary causal linear deviation with invisible order flow. It replaces the claim at $H=160$ with the correct calibration. For 8.23 (`vt:st:23`) the remainder verifier of v40.1 is no longer used (its bounds had no written derivation and left out terms of second order); a new program gives the stronger bounds $-2.20\times10^{-4}$ and $-4.4\times10^{-17}$, which imply the old ones. In all three the output of the programs is taken as given.
- One theorem is stronger: 1.168 (`lf:T:exp`) gives a finite expected integral of $J$ also when $S=0$.

## v40.1, 24 December 2026, 06:34:21 UTC

- Consistency audit of 106 items and a shorter abstract.

## v40.0 (Ledger L), 24 December 2026, 05:20:36 UTC

- Round trips with a moving fundamental (Section 7.15, Theorem 7.84): with `N >= 2` insiders there are no profitable round trips on any transition solution, for all primitives, so the capacity cap of `v39.0` is removed. With `N = 1` this is proved only in explicit ranges, and the older gap certificate fails on a computed solution (floating point).
- Mimicry principle (Section 10.13): every equilibrium of the on-demand capacity game whose price rule is square integrable on Brownian paths earns surplus `Pi >= F_c(2k/pi)` (`0.4656` at the benchmark `sigma_z = Sigma = 1`, `a = 1/4`, `k = 1/10`), and no stationary equilibrium has a constant-impact linear price. No equilibrium is shown to exist.
- Threshold rules (Section 10.14): the gap between the best threshold rule found and `F_c(k/3)` changes sign near `a_* ~ 0.15` to `0.16`. Numerical only.
- Two Lean 4 cores (`lean/v400_cores/`): the sharp reverse Pinsker constant on every finite simplex, and the Jacobi lot-corner round-trip algebra (conditional on an assumed transition path). Sections 7.15, 10.13 and 10.14 have no Lean core.

## v39.0 (Ledger K), 24 December 2026, 02:54:30 UTC

- Push decoys (Section 10.12): for every `a >= 0`, privately randomised push decoys with exact retraction attain profit at least `F` at variance `V <= C F / ln(1/F)`. This settles the Brownian case `a = 0` in the negative.
- No decoy or silent-state burst profile is incentive compatible in the capacity game, and every rational-coin equilibrium of the push decoy has negative profit.
- Independent private signals at generic costs (Section 7.14): the best-response gain falls geometrically to rounding error in all 34 tested economies (observed, not proved).
- Round trips on transition paths: `Q <= 0` proved for every lot-corner solution at every capacity rent, and below an explicit capacity threshold for a moving fundamental.
- Threshold ceiling study completed: 11 of 11 runs, pooled 0.56006 (s.e. 0.00002) against `F_c(k/3) = 0.55848` (floating point).
- Three Lean 4 cores (`lean/v390_cores/`).

## v38.0 (Ledger J), 24 December 2026, 01:08:40 UTC

- Correction: the transition proposition `jbs:prop:path` (Proposition 7.33) of `v36.0` and `v37.0` was false for time-varying price coefficients. No published number is withdrawn.
- Question (O2) decided in the negative: privately randomised decoy bursts leave no variance floor linear in the profit (prescribed profiles, not equilibria).
- A Law I verification theorem, the sharp constant `K(q) = L(q_min)`, independent private signals in closed form on a one-parameter family of costs, transition existence near the largest capacity rent, and closed loops without delay.
- Three Lean 4 cores (`lean/v380_cores/`).
