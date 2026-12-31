# Disagreements with published statements

This page records cases where a result from *The Price of Being Right* (checked in Lean 4, unless explicitly marked as on paper below) contradicts a theorem or claim stated in another published paper or preprint.

For each disagreement we give giving the exact source, version, and statement checked, what our formal proof covers versus what remains on paper, and links to the verification files. No authors have been contacted. If you spot an error in our formalization, an unstated convention in the source, or a newer version or correction that resolves the disagreement, please open an issue or send a correction — we will update this page promptly.

> **Scope note:** This page lists contradictions with **stated theorems or claims** (plus the withdrawn direction of Bayraktar and Yu, 2018), and one disproved conjecture (item 9), labelled as such. Answers to questions that authors explicitly marked as open conjectures or unresolved (for example, `medrano-vives-existence`, `rosu-2009-price-overshooting`, `banerjee-et-al-2023-redundant-information-uniqueness`, `abmf-degroot-prob-matching`, and `zhou-etal-prepayment-alpha-zero`) appear on the main results page rather than here.

---

## 1. Regular networks and coordination (`regular-networks-coordination`)

### (a) Published statement
- **Primary contradicted theorem:** Zhang and Vasconcelos (2024), `arXiv:2403.15683v1` (23 March 2024), **Theorem 3**, pp. 6–7:
  > "Let $G_R$ and $G_I$ be a regular graph and an irregular graph with the same number of vertices and edges, respectively. Suppose LLL is performed on both networks with the same rationality level $\beta$. The corresponding steady-state success probabilities satisfy: $\mu_R(a^\star \mid \beta) > \mu_I(a^\star \mid \beta)$."
  On p. 7 the preprint adds that this "holds for any number of nodes and edges, provided that there exists a regular graph with such parameters".
- **Related later preprint (open question answered, plus a border-case remark):** Wang, Akyol, and Vasconcelos (2026), *Learning to Coordinate over Networks with Bounded Rationality*, `arXiv:2604.07751v1` (9 April 2026), **Remark 5**, p. 11 ("Whether exact optimality holds for all $\beta$ remains an open question") and **Theorem 6**, p. 9 (stated for sufficiently small $\beta > 0$ with no explicit $\theta \neq 1/2$ condition).
- **Version status:** `arXiv:2403.15683v1` and `arXiv:2604.07751v1` were read as PDFs. The IEEE CDC 2024 conference version of the 2024 paper was **not opened**; the statement here applies to Theorem 3 **as printed in `arXiv:2403.15683v1`**.

### (b) Our result
Our counterexample shows that Theorem 3 of `arXiv:2403.15683v1` does not hold as stated, and answers Remark 5 of `arXiv:2604.07751v1` in the negative. With $N = 9$ agents and $|E| = 18$ links, there is a connected irregular triangle-free graph that achieves a strictly higher steady-state coordination probability on the optimal action $a^\star = \mathbf{1}$ than every connected $4$-regular graph on $9$ vertices at task difficulty $\theta = \frac{1}{2} - 10^{-15}$ and rationality parameter $\beta = 10^{-5}$. In the proof of Theorem 3 of `arXiv:2403.15683v1`, the step from equation (65) to equation (66) (p. 7) does not hold in general (smaller sum of squared deviations with equal sum does not imply a smaller sum of exponentials).

As a border-case remark on Theorem 6 of `arXiv:2604.07751v1`: for fixed $\theta \neq \frac{1}{2}$, Theorem 6 is not contradicted (the degree term $(1/4 - \theta/2)^2 \sum d_i^2$ dominates as $\beta \to 0$); at $\theta = \frac{1}{2}$ exactly, that term vanishes and triangles govern the small-$\beta$ order, so Theorem 6 requires $\theta \neq \frac{1}{2}$.

*Not claimed:* which networks are optimal in general, that regular networks lose at task difficulties far from $\frac{1}{2}$, or anything about large-network limits (Theorem 8 of the 2026 paper).

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `RegularNetworksCoordination.allOnes_unique_max`: $\mathbf{1}$ is the unique maximizer of the potential for $\theta < \frac{1}{2}$.
  - `RegularNetworksCoordination.irregular_beats_all_4regular`: the explicit irregular triangle-free graph on $9$ vertices with $18$ edges strictly beats every $4$-regular simple connected graph on $9$ vertices at $\theta = \frac{1}{2} - 10^{-15}$, $\beta = 10^{-5}$.
  - `RegularNetworksCoordination.not_regular_always_optimal`: existence of a counterexample within the class of simple connected graphs with fixed $(N, |E|)$ for which a $K$-regular graph exists (witnessed by a circulant $4$-regular graph on $9$ vertices).
  - Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`.
- **Stays on paper / external computation:**
  - That the Gibbs measure `mu` is the stationary distribution of log-linear learning (taken from the source paper).
  - That the IEEE CDC 2024 print matches `arXiv:2403.15683v1` (awaiting access to the IEEE copy).
  - Additional high-precision numerical checks at moderate parameters ($\theta = 0.48, \beta = 0.5$ and $\theta = 0.45, \beta = 0.5$) were computed externally and are **not** in Lean.
  - The algebraic counterexample to the (65)→(66) step ($x = (2, -1, -1)$, $y = (1.8, 0, -1.8)$, $\beta = 1$) was checked by hand.

### (d) Lean file & verification paths
- Lean proof & counterexample: [`proofs/open-problems-solved/regular-networks-coordination/Main.lean`](proofs/open-problems-solved/regular-networks-coordination/Main.lean) (SHA-256: `433676a73b4f5b2948119f8bd249a2e95dc3c771b2f8e8cd191697ced7828a9c`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If a published version (including the IEEE CDC 2024 proceedings) or a later revision modifies Theorem 3 of `arXiv:2403.15683v1` (for example by restricting the range of $(\theta, \beta)$ or adding a condition on the graph family), or if any discrepancy is found in our matching of the potential or stationary distribution, please let us know with the exact reference so this entry can be updated.

---

## 2. Quasi-stationary convergence with an exit boundary (`tsuzuki-forward-value-infinity-finite`)

> **Status flag:** The Lean 4 proof in this project verifies the **Tsuzuki / Champagnat–Villemonais counterexample** (forward value at infinity need not be finite). The direct refutation of **He and Zhang (`arXiv:2208.08911v4`), Theorem 1.1 (`(i) ⇒ (iii)`)** for an exit boundary at $0$ is currently **proved on paper and checked by a second reader**, **not yet formalized in Lean**.

### (a) Published statement
- **Contradicted theorem (preprint, on-paper check):** He and Zhang (2026), `arXiv:2208.08911v4` (12 August 2026), **Theorem 1.1**, implication `(i) ⇒ (iii)` for a one-dimensional diffusion $dX_t = dB_t - q(X_t)\,dt$ on $(0, \infty)$ with $q \in C^1$, killed at $0$, when $0$ is an **exit boundary** and $\infty$ is an entrance boundary.
  - Theorem 1.1 states that under `(i)` (entrance boundary at $\infty$, exit or regular boundary at $0$, certain absorption), there exist a quasi-stationary distribution $\alpha$ and constants $C, c > 0$ such that
    $$\|\mathbb{P}_\mu(X_t \in \cdot \mid T_0 > t) - \alpha\| \le C e^{-ct}$$
    uniformly over **all** initial distributions $\mu$ and all $t$.
- **Related open problem (verified in Lean):**
  - Tsuzuki (2025), *Boundary conditions at infinity for Black–Scholes equations*, `arXiv:2401.05549v4` (22 April 2025), Section 1, p. 3.
  - Champagnat and Villemonais (2018), *Uniform convergence of conditional distributions for absorbed one-dimensional diffusions*, *Advances in Applied Probability* 50, 178–203 (`arXiv:1506.02385v3`, Remark 1, p. 8, and p. 4).
- **Version status:** `arXiv:2208.08911v4` was read directly (pp. 1–5, 9–16; no journal venue listed).

### (b) Our result
Our smooth exit-boundary construction shows that Theorem 1.1, `(i) ⇒ (iii)`, of `arXiv:2208.08911v4` does not hold as stated when $0$ is an exit boundary. Taking $a(u) = u\,g(-\log u)$ with a smooth positive function $g$ having bands $[4^k, 4^k + 1]$ where $g = 2^{k/2}$ (and $(1+n)^2$ away from them, $|n|$ for $n \le -1$), the Lamperti-transformed diffusion $X = F(U)$ satisfies all smoothness and boundary assumptions ($0$ exit, $\infty$ entrance, certain absorption), yet for every fixed $t > 0$ the conditional probability $\mathbb{P}_x(U_t \ge 1 \mid T_0 > t)$ tends to $0$ as the starting point $x = \frac{3}{2} e^{-4^k - 1} \downarrow 0$, contradicting uniform convergence to any quasi-stationary law $\alpha$.

In the proof of `arXiv:2208.08911v4`, step (3.8) (and (3.9) with it, p. 14) applies the $L^1(\beta)$ bound (3.1) as if it gave a uniform-in-start bound for the function $g/\eta_1$, which is unbounded near an exit boundary $0$.

*Not claimed:* nothing is stated here against Theorem 1.1 when $0$ is a **regular** boundary, nor against the equivalence `(i) ⇔ (ii)`.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `ForwardValue.forward_value_infinite` (`night/tsuzuki-forward-value/Main.lean`): constructs the strict-local-martingale diffusion counterexample answering Tsuzuki (`arXiv:2401.05549v4`) and Champagnat–Villemonais (`arXiv:1506.02385v3`) in the negative. Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`.
- **Stays on paper (checked by a second reader):**
  - The direct contradiction with **He and Zhang (`arXiv:2208.08911v4`), Theorem 1.1 (`(i) ⇒ (iii)`)**, including the smooth Lamperti transform $X = F(U)$, boundary classifications (exit at $0$, entrance at $\infty$), and band survival estimate (`HE_ZHANG_CHECK.md`, verified in `STATEMENT_CHECK.md`).
  - Three standard facts invoked by `Main.lean`: existence of a weak solution, the Feller/integral strict-local-martingale criterion (3.1), and monotonicity of $y \mapsto \mathbb{E}_y[Y_T]$.
  - Numerical illustration on two grids (`check_hz.py` / `check_hz.out`).

### (d) Lean file & verification paths
- Lean proof (Tsuzuki / Champagnat–Villemonais): [`proofs/open-problems-solved/tsuzuki-forward-value-infinity-finite/Main.lean`](proofs/open-problems-solved/tsuzuki-forward-value-infinity-finite/Main.lean) (SHA-256: `5a31ecf7e1a609f6111998bca795a1d3605c156928c0eeaa881d65ed63cc6f99`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
Because the direct smooth exit-boundary contradiction with `arXiv:2208.08911v4` is currently checked on paper rather than in Lean, and because `arXiv:2208.08911v4` is a preprint that may receive later revisions, we welcome any correction to the construction, boundary classification, or reading of Theorem 1.1 and equation (3.8).

---

## 3. NUPBR and NLABP vs. SCLMS under proportional transaction costs (`bayraktar-yu-2018-erratum-sclms-nlabp`)

> **Note:** The authors themselves withdrew the proof of `(1) ⇒ (2)` in an erratum of September 2025. We include this entry because our Lean-checked counterexample settles the **statement itself** (not only the withdrawn proof steps). The published 2018 *Mathematical Finance* PDF (`10.1111/mafi.12155`) was **not directly opened**; the erratum quotes Definitions 1–2 and Theorem 2.8, and `arXiv:1312.3917v6` supplies the remaining definitions.

### (a) Published statement
- **Original published theorem:** Bayraktar and Yu (2018), *On the market viability under proportional transaction costs*, *Mathematical Finance* 28(3), 800–838 (`doi:10.1111/mafi.12155`), **Theorem 2.8** (numbered **Theorem 2.1**, p. 6 in `arXiv:1312.3917v6`), direction `(1) ⇒ (2)`.
- **Erratum:** Bayraktar and Yu (2025), *Erratum to 'On the market viability under proportional transaction costs'*, `arXiv:1312.3917v7` (15 September 2025), **Theorem 1**, pp. 1–3:
  - `(1)` $S$ satisfies the NUPBR and NLABP conditions with transaction cost $\lambda$ in the robust sense.
  - `(2)` There exists a strictly consistent local martingale system (SCLMS) $(\tilde{S}, Z)$ for the market with transaction cost $\lambda$.
- In the erratum, the authors withdraw the proof of `(1) ⇒ (2)`, write that they "unfortunately cannot fix this error at the moment", and note that "our proposed NLABP condition likely is not weak enough to guarantee the existence of SCLMS".
- **Version status:** `arXiv:1312.3917v7` (whole) and `arXiv:1312.3917v6` (pp. 2–8) were read directly. The paywalled *Mathematical Finance* 28(3) (2018) PDF was **not opened**.

### (b) Our result
Our counterexample shows that the implication `(1) ⇒ (2)` of Theorem 2.8 (Theorem 1 of the erratum) does not hold as stated, and that in fact not even a consistent local martingale system (CLMS) exists. On horizon $T = 3$ with discrete probability space $\Omega = \mathbb{N}$, $\mathbb{P}(\{k\}) = 2^{-(k+1)}$, filtration trivial on $[0, 1)$ and full on $[1, 3]$, deterministic step price $S = (1, 2, 4)$ on $[0, 1), [1, 2), [2, 3]$, and constant proportional cost $\lambda = \frac{1}{2}$, both NUPBR and NLABP hold in the robust sense (witnessed simultaneously by $S' = S$ and $\lambda' = \frac{2}{5}$, both spread gaps $\ge \frac{1}{10}$), even without any stock-position bound $M$ and with stationary stopping times $\tau_n \uparrow 3$. Yet no CLMS (and hence no SCLMS) exists.

The same market admits a concrete open arbitrage at $T = 3$ under $\lambda = \frac{1}{2}$ (buy $1$ share at $t = 0^+$, sell at $t = 2^+$, deterministic gain $\frac{1}{2}$).

*Not claimed:* which alternative condition should replace NLABP, whether `(1) ⇒ (2)` holds under stronger assumptions (such as continuous prices or finite $\Omega$), or any change to the converse direction `(2) ⇒ (1)`.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `BayraktarYuErratum.bayraktar_yu_erratum_counterexample`: proves `RobustCondition1 market ∧ RobustNUPBR market ∧ RobustNLABP market ∧ ¬ Nonempty (CLMS market) ∧ ¬ Nonempty (SCLMS market)` over general finite-variation `F_{t-}`-measurable strategies on $[0, 3]$ (strictly larger than predictable strategies) and `CLMS` without the semimartingale requirement (strictly larger class).
  - `BayraktarYuErratum.open_arbitrage_at_T`: verifies admissibility and deterministic terminal liquidation value $\frac{3}{2}$ for the concrete open-arbitrage strategy under $\lambda = \frac{1}{2}$.
  - Filtration right-continuity on $[0, 3)$, triviality of $\mathcal{F}_0$, null-set characterization (`∅` only), stationarity of $\tau_n$, and $\mathbb{P}(\tau_n = 3) \to 1$ are all proved in Lean.
  - Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`.
- **Stays on paper / external gaps:**
  - Direct comparison against the paywalled *Mathematical Finance* 28(3) (2018) PDF (only `arXiv:1312.3917v6` and `arXiv:1312.3917v7` were opened).
  - In `SCLMS`, `Main.lean` uses pointwise strict inequality rather than the uniform gap $\inf_t(\lambda_t S_t - |S_t - \tilde{S}_t|) > 0$ (making nonexistence strictly stronger).
  - Exact rational stress test on discrete trees (`attack_search.py`).

### (d) Lean file & verification paths
- Lean proof & counterexample: [`proofs/open-problems-solved/bayraktar-yu-2018-erratum-sclms-nlabp/Main.lean`](proofs/open-problems-solved/bayraktar-yu-2018-erratum-sclms-nlabp/Main.lean) (SHA-256: `7656df64d83f49a91ad989d6fa1d928439b4b39649650295e5bc3e69b881d4fc`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If the published *Mathematical Finance* (2018) text contains an additional hypothesis on the market, stopping times, or predictable strategies not present in `arXiv:1312.3917v6` or quoted in `arXiv:1312.3917v7`, or if a subsequent erratum or paper addresses `(1) ⇒ (2)`, please share the exact wording and reference so we can update this entry.

---

## 4. Existence of trading equilibria with transparent prices (`ostrizek-2026-existence-transparent-prices`)

### (a) Published statement
- **Primary contradicted theorem:** Franz Ostrizek and Elia Sartori (July 2026), *The Noise is in the Mind: Existence of Trading Equilibria with Transparent Prices* (working paper, July 2026, 37 PDF pages; earlier version: CSEF Working Paper No. 730, July 2024, OpenAlex `W7112319345`), **Theorem 1**, p. 11:
  - Under Assumption 1 (p. 7: regular economy in the sense of Definition 1, $N \ge 3$, and $\Lambda_1 < \mathbf{1}\Lambda_2^\top + \Lambda_p$), an equilibrium (Definition 2, p. 9) exists if and only if:
    - `(1)` $\Lambda_z > 0$, or
    - `(2)` $\Lambda_z = 0$ and either `(a)` $b(\vartheta) > 0$, or `(b)` $b(\vartheta) < 0$ and (3.6) holds.
- **Version status:** The July 2026 working paper PDF (37 pages) was inspected across all pages, with pp. 1–12 and 28–30 visually checked at high resolution for the independent statement check. No author has been contacted. The full text of the earlier July 2024 CSEF Working Paper No. 730 (`wp730.pdf`) was **not diffed line-by-line** against the July 2026 draft.

### (b) Our result
Our two concrete $N = 3$ examples show that Theorem 1 does not hold as stated in either part `(1)` ($\Lambda_z > 0$) or part `(2)(a)` ($\Lambda_z = 0$, $b(\vartheta) > 0$). From the matching-coefficients condition (2.12) and Lemma 1 (p. 9), any equilibrium pair $(\beta, \gamma)$ with $\beta \neq 0$ and $\gamma \neq 0$ satisfies
$$\beta(\tau_0 + \hat{\tau}_s + \hat{\tau}_p(\beta)) = \gamma D(\beta), \qquad D(\beta) := \hat{\tau}_s + \hat{\tau}_p(\beta)\left(1 + \frac{\Lambda_p}{\mathbf{1}\Lambda_2^\top - \Sigma_{11}^{-1}\Sigma_{12}\Lambda_2^\top}\right).$$
The proof of Proposition 1 (p. 29) silently divides by $D(\beta)$ when rewriting this identity as equation (3.4), and the proof of Theorem 1 (pp. 11, 29) claims that the matching-coefficients equations always admit a solution. Whenever $\mathbf{1}\Lambda_2^\top - \Sigma_{11}^{-1}\Sigma_{12}\Lambda_2^\top < 0$ and $\Lambda_p > -(\mathbf{1}\Lambda_2^\top - \Sigma_{11}^{-1}\Sigma_{12}\Lambda_2^\top)$, the term in parentheses is negative and $D(\beta)$ can vanish identically, forcing $\beta = 0$ and contradicting $\beta \neq 0$.

- **Linear witness (`linearWitness`, refuting Theorem 1(2)(a)):** $N = 3$, $\tau_0 = \tau_s = \rho = 1$, $\Sigma_{11} = 1$, $\Sigma_{12} = (2, 2)$, $\Sigma_{22} = \begin{pmatrix} 5 & 4 \\ 4 & 5 \end{pmatrix}$ (strictly positive definite, leading minors $1, 1, 1$), $\Lambda_1 = 1$, $\Lambda_2 = (1, 1)$, $\Lambda_p = 3$, $\Lambda_z = 0$. All conditions of Section 2, Definition 1, and Assumption 1 hold, $b(\vartheta) = 6 > 0$, yet $D = 1 + 2(1 + 3/(-2)) = 0$, forcing $\beta \cdot 4 = 0$.
- **Nonlinear witness (`nonlinearWitness`, refuting Theorem 1(1)):** $N = 3$, $\tau_0 = \tau_s = \rho = 1$, $\Sigma_{11} = 1$, $\Sigma_{12} = (2, 2)$, $\Sigma_{22} = \begin{pmatrix} 11/2 & 4 \\ 4 & 11/2 \end{pmatrix}$ (strictly positive definite, leading minors $1, 3/2, 9/4$), $\Lambda_1 = 1$, $\Lambda_2 = (1, 1)$, $\Lambda_p = 4$, $\Lambda_z = 7/2 > 0$. Matching coefficients yields $(2\beta - 7)(36\beta^2 - 32\beta + 35) = 0$; since the quadratic factor is strictly positive for all real $\beta$, $\beta = 7/2$ is the unique real root, where $\hat{\tau}_p(7/2) = 1$ and $D(7/2) = 0$, forcing $(7/2) \cdot 3 = 0$.

*Not claimed:* Outside the zero-measure surface $D(\beta) = 0$, our numerical sweeps did not find failures of Theorem 1(2)'s sign condition when $q > 0$ and $b(\vartheta) \neq 0$. Nothing is claimed against Corollary 1 ($\Sigma_{12} = 0$, where $D(\beta) > 0$ automatically) or against Propositions 1–5 as conditional/asymptotic statements.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `OstrizekSartori2026Audit.counterexample_theorem1_part2a`: proves `isValidEconomy linearWitness ∧ isLinear linearWitness ∧ satisfiesAssumption1 linearWitness ∧ bCand linearWitness > 0 ∧ ¬ ∃ beta gamma : ℝ, isEquilibrium linearWitness beta gamma`.
  - `OstrizekSartori2026Audit.counterexample_theorem1_part1`: proves `isValidEconomy nonlinearWitness ∧ satisfiesAssumption1 nonlinearWitness ∧ nonlinearWitness.Lz > 0 ∧ ¬ ∃ beta gamma : ℝ, isEquilibrium nonlinearWitness beta gamma`.
  - Both theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide` (Lean 4.36.0 / Mathlib).
- **Stays on paper / external checks:**
  - Independent statement check verifying equation-by-equation correspondence against the rendered July 2026 PDF and confirming no unmodeled hypothesis excludes either witness (`VERDICT: YES`).
  - Prior-correction search across web, OpenAlex, OpenCitations, Zenodo, arXiv, DataCite, and GitHub (`VERDICT: YES`, no prior correction or counterexample found; note that 13 of 15 individual DataCite creator queries timed out at 15s and were covered by a combined Zenodo query returning 0 hits).
  - Line-by-line comparison against the earlier July 2024 CSEF Working Paper No. 730 PDF (`wp730.pdf`) was not performed.

### (d) Lean file & verification paths
- Lean proof & counterexamples: `proofs/disagreements/ostrizek-2026-existence-transparent-prices/Main.lean` (SHA-256: `2e7913ce078558cf08d422ba669526d922e8640056439a7cf74043f5d442f62a`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If a revised draft of *The Noise is in the Mind* adds a non-vanishing condition $D(\beta) \neq 0$ (or a restriction on $\Sigma_{12}$), or if any convention in Section 2 or Definition 2 excludes either `linearWitness` or `nonlinearWitness`, please share the exact wording and version so we can update this entry.

---

## 5. Uniform-loss automated market making for prediction markets (`moallemi-robinson-zhu-2026-uniform-loss`)

### (a) Published statement
- **Primary contradicted theorem:** Ciamac C. Moallemi, Dan Robinson, and Brian Zhu (2026), *Uniform-Loss Automated Market Making for Prediction Markets*, `arXiv:2607.17428v2` (23 July 2026; extended abstract published at AFT 2026, LIPIcs Vol. 395, Paper No. 14, pp. 14:1-14:3, `doi:10.4230/LIPIcs.AFT.2026.14`), **Theorem 10**, p. 13 (and **Proof B.6**, pp. 31-32):
  - Let $G$ satisfy Assumption 3 and let $(\beta, V^*)$ solve the uniformity BVP (Definition 9). For any $V \in C([0,1]) \cap C^2((0,1))$ with $V(0) = V(1) = 0$ and $V(p) > 0$ for $p \in (0,1)$,
    $$\sup_{p \in (0,1)} \frac{-V''(p) G(p)^2}{V(p)} \ge \beta,$$
    with equality if and only if $V$ is a positive multiple of $V^*$.
- **Version status:** Rendered PDF pages of `arXiv:2607.17428v2` were inspected at high resolution: pp. 6-8 (Assumption 3, Sections 2.2-2.3), pp. 9-11 (Section 3, Assumption 5, Propositions 6-8), pp. 12-13 (Definition 9, Theorem 10, Theorem 11), p. 15 (Section 4.2 logistic/CPMM example), pp. 29-30 (Lemma 16 proof), and pp. 31-32 (Proof B.6). No author has been contacted.

### (b) Our result
Our example shows that Theorem 10 does not hold as stated, even for the paper's own canonical **logistic / CPMM** eigenpair (Section 4.2, p. 15): $G(p) = p(1-p)$ (satisfying Assumption 3(i)-(iii)), $\beta = 1/4$, and $V^*(p) = 2\sqrt{p(1-p)}$ (solving Definition 9: $G(p)^2 (V^*)''(p) + \frac{1}{4} V^*(p) = 0$ on $(0,1)$, $V^*(0) = V^*(1) = 0$, $V^* > 0$ on $(0,1)$).

Take $V(p) = (p(1-p))^{1/4} = \sqrt{\sqrt{p(1-p)}}$. It satisfies every hypothesis of Theorem 10: $V \in C([0,1]) \cap C^2((0,1))$, $V(0) = V(1) = 0$, and $V(p) > 0$ on $(0,1)$. In addition, $V''(p) = \frac{4p(1-p) - 3}{16 V(p)^7} < 0$ everywhere on $(0,1)$, so $V$ is strictly concave (with Inada endpoint limits $V'(0^+) = +\infty$, $V'(1^-) = -\infty$, and positive reserve demands on $(0,1)$). Yet for every $p \in (0,1)$,
$$\frac{-V''(p) G(p)^2}{V(p)} = \frac{3 - 4p(1-p)}{16} < \frac{3}{16} < \frac{1}{4} = \beta,$$
so $\sup_{p \in (0,1)} \frac{-V''(p) G(p)^2}{V(p)} \le \frac{3}{16} < \frac{1}{4} = \beta$.

In **Proof B.6** (pp. 31-32), the argument silently introduces an integration-by-parts boundary condition and an $H_0^1(0,1)$ Rayleigh-quotient domain that are absent from Theorem 10 and fail even for the eigenfunction $V^*(p) = 2\sqrt{p(1-p)}$ itself: $V^*(p)(V^*)'(p) = 2(1 - 2p)$, so $[-V^*(p)(V^*)'(p)]_{\varepsilon}^{1-\varepsilon} = 4(1 - 2\varepsilon) \to 4 \neq 0$ as $\varepsilon \searrow 0$, and both Rayleigh-quotient integrals diverge ($\int_0^1 |(V^*)'(p)|^2\,dp = \int_0^1 G(p)^{-2} V^*(p)^2\,dp = +\infty$).

*Not claimed:* Adding $V \in H_0^1(0,1)$ (with concavity) repairs the integration-by-parts lower bound, though it excludes the logistic/CPMM eigenfunction $V^*$ from the equality case. Nothing is claimed against cases where $G(p)$ vanishes more slowly than linearly (such as Wright-Fisher, $G(p) = \sqrt{p(1-p)}$).

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `Thm10Counterexample.thm10_false`: proves existence of `G`, `V_star`, `V`, `β` (instantiated by `G(p) = p(1-p)`, `β = 1/4`, `V_star(p) = 2*sqrt(p(1-p))`, `V(p) = sqrt(sqrt(p(1-p)))`) satisfying Assumption 3(i)-(iii), the Definition 9 BVP, `Continuous V`, `ContDiffOn ℝ 2 V (Set.Ioo 0 1)`, `V 0 = 0`, `V 1 = 0`, `∀ p ∈ Set.Ioo 0 1, 0 < V p`, strict concavity `∀ p ∈ Set.Ioo 0 1, deriv (deriv V) p < 0`, and `sSup { r | ∃ p ∈ Set.Ioo 0 1, r = -deriv (deriv V) p * G p ^ 2 / V p } < β`. Verified with `#print axioms thm10_false` depending only on `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, and zero `native_decide` (Lean 4.36 / Mathlib, exit code 0).
  - `Thm10Counterexample.proof_b6_boundary_term_ne_zero`: proves that for `0 < ε < 1/2`, `(-V_star (1 - ε) * deriv V_star (1 - ε)) - (-V_star ε * deriv V_star ε) = 4 * (1 - 2 * ε)`. (Note: `#print axioms` is run on `thm10_false` in the file.)
- **Stays on paper / external checks:**
  - Independent statement check confirming exact wording match and that no unmodeled hypothesis excludes `V(p) = (p(1-p))^(1/4)` (`VERDICT: YES`).
  - Assumption 3(iv) concerns only the information clock `h(t)` and does not enter Definition 9 or Theorem 10.
  - Prior-correction search across arXiv, DataCite, DROPS Dagstuhl, OpenAlex, web, authors' pages, Zenodo, and GitHub (`VERDICT: YES`, no prior correction or counterexample found; minor non-blocking access gaps documented in `SECOND_SEARCH_THM10.md`).
  - The one-parameter family `V_α(p) = (p(1-p))^α`, the non-uniqueness function `sqrt(p(1-p))(C - ln(p(1-p)))`, the sine-profile numerical check, and the divergence of the two Rayleigh-quotient integrals for `V*` are checked analytically/numerically on paper rather than in Lean.

### (d) Lean file & verification paths
- Lean proof & counterexample: `proofs/disagreements/moallemi-robinson-zhu-2026-uniform-loss/Main_thm10.lean` (SHA-256: `bc114db265093795e8b48adcb8f87fba540d587851fc19ef4470907f3aacd605`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If a later revision of *Uniform-Loss Automated Market Making for Prediction Markets* adds a Sobolev or principal-solution boundary condition to Theorem 10, or if any convention in Assumption 3, Definition 9, or Section 3 excludes `V(p) = (p(1-p))^(1/4)`, please share the exact wording and version so we can update this entry.

---

## 6. Informed trading when anticipating future information (`kyle-meets-friedman-2025`)

### (a) Published statement
- **Primary contradicted theorem:** Hongjun Yan, Liyan Yang, Xueyong Zhang, and Deqing Zhou (2025), *Kyle Meets Friedman: Informed Trading When Anticipating Future Information* (working paper, dated 4 March 2025, 51 PDF pages; SSRN `10.2139/ssrn.4737312` and `10.2139/ssrn.5042739`; earlier title: *To Dissimulate or Not to Dissimulate? Insider Trading When Anticipating Future Information*), **Proposition 6**, printed p. 27 (PDF p. 29):
  - Under imperfect disclosure ($d_n = x_n + \epsilon_n$, $\epsilon_n \sim \mathcal{N}(0, \sigma_\epsilon^2)$) and condition (52),
    $$\frac{\sigma_u^2 - \sigma_\epsilon^2}{\sigma_u^2}(\Sigma_{n-1} + \sigma_{F_n}^2) > \frac{\Sigma_{n-1} + \sigma_{F_n}^2 + \cdots + \sigma_{F_N}^2}{N - n + 1}, \quad n = 1, \dots, N-1,$$
    Proposition 6 states that: `(i)` the insider uses a mixed strategy ($\sigma_{z_n}^2 > 0$) for $n = 1, \dots, N-1$ and a pure strategy ($\sigma_{z_N}^2 = 0$) in period $N$, with parameters given in the proposition where $\{k_1, \dots, k_N\}$ solve (53), $\max \sum_{n=1}^{N-1} k_n + \rho k_N$ subject to (15) with $\rho \equiv \sqrt{\sigma_u^2 / (\sigma_u^2 + \sigma_\epsilon^2)}$; and `(ii)` the insider's commitment value is zero.
- **Version status:** The 4 March 2025 working paper PDF (51 pages) was read directly, with pp. 8-12, 26-29, and 38-42 (and PDF p. 29 at high resolution) checked visually for the independent statement check. No author has been contacted.

### (b) Our result
Three related failures occur in Proposition 6 whenever disclosure noise is positive ($\sigma_\epsilon^2 > 0$), witnessed by two concrete $N = 2$ economies (with $\sigma_u^2 = 1$, $\sigma_\epsilon^2 = 1/3$, so $\rho^2 = 3/4$):

1. **Condition (52) is not sufficient for $\sigma_{z_1}^2 > 0$ even under (53).** In the proof of Proposition 6 (PDF p. 42 / printed p. 40), the authors substitute equal per-period usage $k_n^2 = (\Sigma_{n-1} + \sigma_{F_n}^2 + \cdots + \sigma_{F_N}^2)/(N - n + 1)$ into (A.48) rather than the actual maximizer of (53), which has $k_n^2 = (\Sigma_{n-1} + \sigma_{F_n}^2 + \cdots + \sigma_{F_N}^2)/(N - n + \rho^2)$. At $N = 2$, $\sigma_u^2 = 1$, $\sigma_\epsilon^2 = 1/3$, $\sigma_{F_1}^2 = 1$, $\sigma_{F_2}^2 = 1/5$, condition (52) holds strictly ($2/3 > 3/5$), yet the unique maximizer of (53) subject to (15) is $(k_1^2, k_2^2) = (24/35, 18/35)$ with $\Sigma_1 = 11/35 > 0$, which yields $\sigma_{z_1}^2 = -1/70 < 0$.
2. **Proposition 6's parameters invert $\rho$ vs. $1/\rho$ and violate Theorem 5 equations (48)-(49).** Equating period $N$'s $\alpha_{N-1} = 1/(4\lambda_N) = \sigma_u / (2k_N)$ with period $N-1$'s equations (48)-(49) yields $k_{N-1} = \rho k_N$, the inverse of (53)'s first-order condition $k_N = \rho k_{N-1}$. At $N = 2$, $\sigma_u^2 = 1$, $\sigma_\epsilon^2 = 1/3$, $\sigma_{F_1}^2 = 1$, $\sigma_{F_2}^2 = 0$ (and for every small positive $\sigma_{F_2}^2 \in (0, 1/6)$), condition (52) holds strictly ($2/3 > 1/2$) and Proposition 6's (53) maximizer $(k_1^2, k_2^2) = (4/7, 3/7)$ even gives $\sigma_{z_1}^2 = 1/14 > 0$, yet equation (48) evaluates to $1 - 2\alpha_1(\lambda_1' + \gamma_1) = -1/3 \neq 0$ and equation (49) evaluates to $-2/(3\sqrt{21}) < 0$.
3. **The insider's commitment value is strictly positive when $\sigma_\epsilon^2 > 0$.** In the same $N = 2$ economy ($\sigma_{F_1}^2 = 1$, $\sigma_{F_2}^2 = 0$), the true no-commitment equilibrium $(k_1^2, k_2^2) = (3/7, 4/7)$ yields total expected profit $E[\pi_1 + \pi_2] = 2/\sqrt{7}$, strictly below the feasible commitment strategy $(k_1^2, k_2^2) = (4/7, 3/7)$ (with $\sigma_{z_1}^2 = 1/14 > 0$), which satisfies (43)-(45) and (A.38) and yields $E[\pi_1 + \pi_2] = \sqrt{7}/(2\sqrt{3})$ (since $(2/\sqrt{7})^2 = 48/84 < 49/84 = 7/12$).

*Not claimed:* All other audited statements (Theorems 1-5, Propositions 1-4, and Proposition 7) were checked analytically and numerically with no substantive discrepancy found. The special case $\sigma_\epsilon^2 = 0$ (perfect disclosure, $\rho = 1$) is unaffected.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `KyleMeetsFriedman2025.prop6_cond52_insufficient`: verifies condition (52) holds strictly, $(k_1^2, k_2^2) = (24/35, 18/35)$ uniquely maximizes (53) subject to (15), $\Sigma_1 = 11/35 > 0$, and Proposition 6's formula gives $\sigma_{z_1}^2 = -1/70 < 0$.
  - `KyleMeetsFriedman2025.prop6_violates_thm5_and_commitment`: verifies condition (52) holds strictly, $(k_1^2, k_2^2) = (4/7, 3/7)$ yields $\sigma_{z_1}^2 = 1/14 > 0$ yet violates Theorem 5 equations (48)-(49), the swapped pair $(3/7, 4/7)$ satisfies (48)-(49) with $\sigma_{z_1}^2 = 5/28 > 0$, and commitment profit $\sqrt{7}/(2\sqrt{3})$ strictly exceeds no-commitment profit $2/\sqrt{7}$.
  - Axioms: `propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide` (Lean 4.36.0 / Mathlib, exit code 0).
- **Stays on paper / external checks:**
  - Independent statement check matching equations (43)-(49), (52)-(53), Proposition 6 formulas, and expected profit against rendered PDF pages and confirming no unmodeled hypothesis excludes either $N = 2$ witness, plus perturbation check for $\sigma_{F_2}^2 \in (0, 1/6)$ (`VERDICT: YES`).
  - Second prior-correction search across web, Crossref, OpenCitations v2, Semantic Scholar DOI lookups, Zenodo, DataCite (including 1,639/1,639 records for the 15 frequent depositors), and GitHub (`VERDICT: YES`, no prior correction or counterexample found; OpenAlex and Semantic Scholar keyword search returned HTTP 429 and are logged in `SECOND_SEARCH.md`).
  - Full-text reads of the two citing journal articles (`10.1016/j.intfin.2025.102259`, `10.1016/j.jedc.2025.105100`) and direct SSRN PDF downloads were not performed.

### (d) Lean file & verification paths
- Lean proof & counterexamples: `proofs/disagreements/kyle-meets-friedman-2025/Main.lean` (SHA-256: `c268241d306ca4b3f7fc29ef70ad0fc9e68a1c17067d0faa15b6b23367711556`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If a later revision of *Kyle Meets Friedman: Informed Trading When Anticipating Future Information* corrects condition (52), swaps $\rho$ and $1/\rho$ in (53), or revises the zero-commitment-value claim in Proposition 6(ii), or if any convention in Sections 2.1 or 3.4 excludes our $N = 2$ witnesses, please share the exact wording and version so we can update this entry.

---

## 7. Risk sharing, measuring variability, and distortion riskmetrics (`lauzier-lin-wang-2025-risk-sharing`)

### (a) Published statement
- **Primary contradicted theorems:** Jean-Gabriel Lauzier, Liyuan Lin, and Ruodu Wang (2025/2026), *Risk sharing, measuring variability, and distortion riskmetrics*, `arXiv:2302.04034v2` (10 September 2025; published in *Mathematical Finance* 36(2), 330-351, 2026, `doi:10.1111/mafi.70007`, published online 24 September 2025):
  - **Theorem 4(ii)**, pp. 21-22: claims Pareto optimality of the median-shifted allocation with $c \in [Q_{1/2}^-(X), Q_{1/2}^+(X)]$ for agents using $\mathrm{IQD}_{\alpha_i}$ ($i \in I$) and concave distortion riskmetrics $h_j \in \mathcal{H}^{\mathrm{C}}$ ($j \in N$).
  - **Theorem 3**, p. 18: forward direction of the uniqueness equivalence (up to constant shifts a.s.) in terms of $|M_x| = 1$ for $\mu_X$-a.e. $x$, assuming only $h_1(1) = \cdots = h_n(1)$.
- **Version status:** `arXiv:2302.04034v2` was read directly (rendered PDF pages 5-10, 13-15, 18-22, and 40-45 checked visually). The Wiley *Mathematical Finance* article page (`10.1111/mafi.70007`) returned HTTP 403 (Cloudflare anti-bot challenge; stopped without bypassing), so a verbatim PDF diff between `arXiv:2302.04034v2` and the published journal PDF was **not performed**. Note that Ruodu Wang's author-hosted PDF (`last-modified: 10 Sep 2025`) matches the date of `arXiv:2302.04034v2`. No author has been contacted.

### (b) Our result
Two concrete finite-support examples show that Theorem 4(ii) and the forward direction of the uniqueness equivalence in Theorem 3 do not hold as stated in `arXiv:2302.04034v2`:

- **Counterexample to Theorem 4(ii) (`theorem4_ii_counterexample`):** Take $n = 2$, $I = \{1\}$, $N = \{2\}$, $\alpha_1 = 1/5$, $h_2(t) = \min(3t, 1 - t) \in \mathcal{H}^{\mathrm{C}}$ (continuous, piecewise linear, concave on $[0,1]$, $h_2(0) = h_2(1) = 0$, strictly positive on $(0,1)$), and $X$ uniform on $\{0, 1, 2, 3, 4\}$ (realizable on any atomless probability space and in $L^\infty$). The median is unique ($Q_{1/2}^-(X) = Q_{1/2}^+(X) = 2$), forcing $c = 2$ and yielding risk vector $(\mathrm{IQD}_{1/5}(X_1), \rho_{h_2}(X_2)) = (0, 4/5)$. However, the feasible allocation with shift $c' = 3$ sums to $X$ and achieves risk vector $(0, 3/5) = (0, \rho_{G_1^{1/5}(h_2)}(X))$, strictly Pareto dominating the allocation in Theorem 4(ii). (In `AUDIT.md`, a continuous variant $X \sim \mathrm{Unif}[0,1]$ yields the same strict Pareto domination.)
- **Counterexample to Theorem 3 uniqueness equivalence (`theorem3_uniqueness_fwd_counterexample`):** Take $X$ uniform on $\{0, 1\}$, $h_1(t) = 2\min(t, 1 - t) \in \mathcal{H}^{\mathrm{C}}$, and $h_2(t) = \min(t, 1 - t) \in \mathcal{H}^{\mathrm{C}}$ ($h_1(1) = h_2(1) = 0$). The sum-optimal comonotonic allocation is unique up to constant shifts a.s. (minimized uniquely at $\theta = 0$), yet at $x = 1$ we have $\mu_X(\{1\}) = 1/2 > 0$ and $\mathbb{P}(X > 1) = 0$, so $h_1(0) = h_2(0) = 0$ and $|M_1| = 2 \neq 1$.

*Not claimed:* Section 5 defines $\mathcal{H}^{\mathrm{C}}$ without requiring symmetry (and Figure 3(a) depicts an asymmetric concave distortion), and Theorem 3 states no continuity hypothesis on $X$ (unlike Example 2 on p. 19). Adding symmetry around $1/2$ to $\mathcal{H}^{\mathrm{C}}$ (for Theorem 4(ii)) or continuity/excluding atoms at the essential supremum (for Theorem 3) is not refuted here.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `theorem4_ii_counterexample`: verifies $X$ uniform on $\{0, 1, 2, 3, 4\}$ has unique median $c = 2$, $h_2(t) = \min(3t, 1 - t)$ is concave with $h_2(0) = h_2(1) = 0$ and positive on $(0,1)$, the allocation $(X_1, X_2)$ with $c = 2$ gives $(0, 4/5)$, and $(X_1', X_2')$ with $c' = 3$ sums to $X$ and gives $(0, 3/5) = (0, \rho_{G_1^{1/5}(h_2)}(X))$.
  - `theorem3_uniqueness_fwd_counterexample`: verifies the algebraic core of the uniqueness equivalence failure ($h_1, h_2 \in \mathcal{H}^{\mathrm{C}}$, unique minimizer $\theta = 0$ on $[0, 1]$, and tie $h_1(0) = h_2(0) = \min(h_1(0), h_2(0))$).
  - Axioms: `propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide` (Lean 4.36.0 / Mathlib, exit code 0).
- **Stays on paper / external checks:**
  - Independent statement check confirming exact match against rendered PDF pages and no unmodeled hypothesis excluding either counterexample (`VERDICT: YES`). Note minor formalization omissions recorded there (re-bundling `AB_are_tail_events` and Pareto optimality of $(0, Y)$ in `theorem4_ii_counterexample`, general sorting lemma for `rhoSorted5`, and measure-space packaging of $\mathbb{A}_2^+(X)$ in `theorem3_uniqueness_fwd_counterexample`).
  - Second prior-correction search across arXiv, Crossref (including all 75 *Mathematical Finance* works since Sep 2025), OpenCitations v2, Semantic Scholar (18/18 citing papers inspected), authors' pages, Zenodo, DataCite (3 batches of 5 frequent depositors, all HTTP 200), and GitHub (`VERDICT: YES`, no prior correction or counterexample found).
  - Verbatim PDF diff against the paywalled Wiley article page (`10.1111/mafi.70007`) was not performed.

### (d) Lean file & verification paths
- Lean proof & counterexamples: `proofs/disagreements/lauzier-lin-wang-2025-risk-sharing/Main.lean` (SHA-256: `0139bc5d2cced3db38d7aba56dc819328afe2c47192612736a12dc8a8f8e6f69`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If the published *Mathematical Finance* (2026) PDF or a subsequent erratum adds a symmetry condition to $\mathcal{H}^{\mathrm{C}}$ in Theorem 4(ii), adds a continuity or top-atom exclusion condition to Theorem 3, or resolves either statement differently, please share the exact wording and version so we can update this entry.

---

## 8. The value of information: a puzzle (`kadan-manela-2026-value-info`)

### (a) Published statement
- **Primary contradicted step and inequality:** Ohad Kadan and Asaf Manela (2026), *The Value of Information: A Puzzle*, `arXiv:2605.11180v2` (30 August 2026, 71 PDF pages; SSRN `10.2139/ssrn.6242398`), Section 4.2.14, **equation (23) to equation (24)** and **equation (24)**, printed p. 50 (PDF p. 51):
  - Under the stated setup (a stochastic discount factor $M_t > 0$ assumed to be a continuous Itô process with $E[M_t] \le 1$ for all $t$, and log-normality with uniform entropy bound $L(M)$), equation (23) writes
    $$\Omega^M \le \Omega + \int_0^T \sigma(M_t)\,\sigma(dP_t dY_t)\,dt,$$
    and equation (24) asserts
    $$\Omega^M \le \Omega + \sigma(\Omega)\sqrt{e^{2L(M)} - 1},$$
    where the prose defines $\sigma(\Omega)$ as the standard deviation of cumulative informed-trading profits over $[0, T]$, i.e., $\sigma(\int_0^T g_t\,dt)$ with $g_t = \lambda_t \sigma_y^2$.
- **Version status:** `arXiv:2605.11180v2` was read directly (rendered PDF pages 49-52 and 61-62 checked visually, plus full-text search for "martingale", "SDF", "discount factor", and "entropy"). No author has been contacted.

### (b) Our result
The transition from equation (23) to equation (24) replaces the integral of pointwise standard deviations $\int_0^T \sigma(g_t)\,dt$ with the standard deviation of the cumulative sum $\sigma(\int_0^T g_t\,dt)$. By Minkowski's integral inequality, $\sigma(\int_0^T g_t\,dt) \le \int_0^T \sigma(g_t)\,dt$, so this step reverses the inequality for an upper bound.

Without a martingale assumption on the SDF $M_t$ (nowhere assumed in the 71-page PDF), equation (24) itself fails strictly:
- **Discrete two-state, two-period witness (`Main.lean`):** With $g_1 = M_1 = (3/2, 1/2)$, $g_2 = M_2 = (1/2, 3/2)$, and $dt = 1/2$ on two equiprobable states, we have $g_t > 0$, $M_t > 0$, $E[M_t] = 1 \le 1$, cumulative profit $\Pi = 1$ identically ($\Omega = 1$, $\sigma(\Omega) = 0$), and $\Omega^M = 5/4 > 1 = \Omega + \sigma(\Omega)\sqrt{e^{2L(M)} - 1}$. Scaling $M_t$ by $9/10$ gives strict $E[M_t] < 1$ with $\Omega^M = 9/8 > 1$.
- **Continuous-time log-normal Itô witness (`AUDIT.md` / `verify.py`):** Using an Ornstein-Uhlenbeck process $dx_t = -\kappa x_t\,dt + \eta\,dB_t^M$ with $M_t = \exp(x_t - v(t)/2)$ (strictly positive, continuous Itô process, log-normal at every $t$, $E[M_t] = 1$, or $M_t e^{-rt}$ with strict $E < 1$, and uniform entropy bound $L(M) = L(M_1) \approx 0.249916$) and adapted strictly positive $\lambda_t$ yields a cumulative-profit example satisfying Assumptions 1-4 with $\Omega^M = 1.0642389404 > 1$.

*Not claimed:* Propositions 1-4 themselves are clean. As noted in `AUDIT.md`, if $M_t$ is additionally assumed to be a martingale with $E[M_t] = 1$ and $g_t$ is adapted, equation (24) can be recovered directly from equation (22) without passing through equation (23).

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:**
  - `eq22_holds_with_equality`, `eq23_to_eq24_step_fails`, `eq24_counterexample`, and `eq24_counterexample_strict`: prove the exact discrete two-state, two-period analogue for both $E[M_t] = 1$ and strict $E[M_t] < 1$, showing eq. (22) holds with equality, the Minkowski step fails strictly, and eq. (24) fails strictly.
  - Axioms: `propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide` (Lean 4.36.0 / Mathlib, exit code 0).
- **Stays on paper / external checks:**
  - The continuous-time log-normal Ornstein-Uhlenbeck Itô process example (Assumptions 1-4, log-normality, and exact covariance formula) is verified analytically and numerically in `AUDIT.md` and `verify.py` rather than in Lean.
  - Independent statement check confirming no unstated martingale or independence hypothesis rules out the counterexamples and that $\sigma(\Omega)$ is defined unambiguously as the standard deviation of cumulative profits (`VERDICT: YES`).
  - Second prior-correction search across arXiv, Crossref, SSRN `10.2139/ssrn.6242398`, Semantic Scholar, OpenCitations v2, Zenodo, DataCite, and GitHub (`VERDICT: YES`, no prior correction or counterexample found; OpenAlex returned HTTP 429 and direct HTTP loads of faculty profile URLs returned HTTP 404).

### (d) Lean file & verification paths
- Lean proof & counterexamples: `proofs/disagreements/kadan-manela-2026-value-info/Main.lean` (SHA-256: `fc94d60526bbcc709f65ceb33422641f17b9ffa95af86351fde10662df063398`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If a later revision of *The Value of Information: A Puzzle* adds a martingale condition on the SDF $M_t$ (or derives equation (24) directly from equation (22) under that condition), please share the exact wording and version so we can update this entry.

---

## 9. Best disclosure by two buyers: a disproved conjecture (`disclosure-full-k1`)

### (a) Published statement
- Halpern, Kehne and Tucker-Foltz (2022), arXiv:2106.13882v2, Section 3.2, Conjecture 3.2, p. 8 (Conjecture 3.1 in IJCAI-22):
  > "P_A = {[0,1/2],[1/2,1]} and P_B = {[0,1]} maximizes expected buyer welfare for the class of partitional equilibria" (Conjecture 3.2, stated as a conjecture, not as a theorem)

### (b) Our result
The conjecture is false. P_A = {[0,1/4],[1/4,1/2],[1/2,1]} with P_B = {[0,1]} gives welfare 265/1536, more than 11/64.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** `HKTRefutation.conjecture32_false` checks the welfare comparison with the standard axioms only.
- **Stays on paper:** That the profiles are equilibria is the argument of the paper and is not in Lean.

### (d) Lean file & verification paths
- Lean counterexample: [`proofs/open-problems-solved/disclosure-full-k1/Refutation.lean`](proofs/open-problems-solved/disclosure-full-k1/Refutation.lean) (SHA-256: `0edcf52a506f11694179c4be48ea5f502e35f9caa435369e779cb465a5588b47`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If a later version of the paper restates the conjecture, or if our welfare formula does not match it, please tell us with the exact reference.

---

## 10. Fixed margins: an equilibrium that an appendix says does not exist (`fardeau-2024-fixed-margin-nonexistence`)

### (a) Published statement
- V. Fardeau, "Arbitrage with financial constraints and market power", Journal of Economic Theory 217 (2024), 10.1016/j.jet.2024.105825, online appendix G.7.1. The appendix states as a result, analytical and numerical, that with equal fixed margins (m0 = m1 = m) there is no equilibrium in which the arbitrageur is unconstrained at time 0 and constrained at time 1.

### (b) Our result
The printed result is false. With a sigma^2 = 1/2, s = m = 1 and initial wealth V0 between 1/2 and 0.59 such an equilibrium exists.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** FixedMargin.exists_u0c1 and FixedMargin.printed_result_false, with the standard axioms only.
- **Stays on paper:** The model is transcribed from the appendix; the main text of the article was not read. The size of the region where the equilibrium exists and its coexistence with other equilibria are not addressed. The claim is a numerical one about an extension in an online appendix, not a theorem of the article: a modest disagreement.

### (d) Lean file & verification paths
- [`proofs/disagreements/fardeau-2024-fixed-margin-nonexistence/Fixed.lean`](proofs/disagreements/fardeau-2024-fixed-margin-nonexistence/Fixed.lean) (SHA-256: `93b8ed49b4d59620c27b29e0332824bf825f0d46a3771c1779a17c5aae64e0fa`)
- The statement check, the search for an earlier answer and the other audit records were made by AI and are kept in the research repository, which is not public.

### (e) Open invitation for correction
If our reading of the appendix does not match the model intended there, please tell us with the exact reference.

---

## 11. An equilibrium said to exist, in a market that has none (`malamud-rostek-2017-uniqueness`)

### (a) Published statement
- Malamud and Rostek, Decentralized Exchange, American Economic Review 107(11), 2017, Theorem 1(iii): 'Equilibrium exists and is locally unique, generically in risk aversions and the covariance matrix.'

### (b) Our result
With one asset, four exchanges and one dealer for each pair of exchanges, the equilibrium equation (15) has no solution for any risk aversions or variance. The uniqueness the authors conjectured holds. Demands that are perfectly flat for some combination of orders are excluded, as in the article. The entry is [problem 141](OPEN_PROBLEMS_SOLVED.md#problem-141-with-many-connected-exchanges-price-impacts-are-settled-in-only-one-way).

### (c) What Lean checks vs. what stays on paper
- Lean checks the four-exchange market with all risk aversions and the variance equal to 1, from the article's equation (15); the general values are a written proof, on paper only. That equation (15) describes the equilibria is taken from the article.

### (d) Lean file & verification paths
- [`proofs/open-problems-solved/malamud-rostek-2017-uniqueness/Main.lean`](proofs/open-problems-solved/malamud-rostek-2017-uniqueness/Main.lean) (theorem `no_solution_four_exchanges`; SHA-256: `4ec948c0552779e950d0998963a136d80e0256912d2195a6694dc0a813e366a5`)
- The written proof for general values is in [`proofs/open-problems-solved/malamud-rostek-2017-uniqueness/PROOF-COMPLETE.md`](proofs/open-problems-solved/malamud-rostek-2017-uniqueness/PROOF-COMPLETE.md).

### (e) Open invitation for correction
If our reading of the article is wrong, or a correction of it exists, please tell us with the exact reference.

---

## 12. Large-N limits of two-state games need not be minimisers (`cecchin-dianetti-2026-closed-loop-selection`)

### (a) Published statement
- Cardaliaguet and Delarue, "Selected topics in mean field games", Proceedings of the ICM 2022, volume 5, page 3691, on whether the large-N limit of the finite two-state game selects minimisers of the control problem: "The answer is yes."

### (b) Our result
Two closed-loop games of the form set out there, with the same control problem, have different limits, and one of them is not a minimiser. The works cited there treat particular costs and are not affected. Before us, Ji Ho Bae (manuscript of 10 October 2026, [github.com/jbaelaw/finite-state-mfg-nonminimizing-selection](https://github.com/jbaelaw/finite-state-mfg-nonminimizing-selection)) gave a three-state potential game with the same failure; merging two of its states gives a two-state one (our observation, not stated there). See [problem 248](OPEN_PROBLEMS_SOLVED.md#problem-248-do-games-with-many-players-pick-the-outcome-the-potential-picks).

No theorem is contradicted. The one defence is that the authors meant the examples studied ("the results mentioned above"); the question and answer themselves carry no such restriction.

### (c) What Lean checks vs. what stays on paper
- Lean checks the pair of two-state games for one smooth cost and every starting share between 32 and 60 percent, and that one of them does not converge to the minimiser. A player's value there is the solution of the backward equation and the distribution of states that of the forward equation; neither is shown to be an expectation over a random process. More general costs are on paper only.

### (d) Lean file & verification paths
- [`proofs/open-problems-solved/cecchin-dianetti-2026-closed-loop-selection/Main.lean`](proofs/open-problems-solved/cecchin-dianetti-2026-closed-loop-selection/Main.lean) (theorem `pair_of_games_full`; SHA-256: `b0672513c62b527794f90678d06b1967787c98c154dffb23d95b4af0fdd1cca8`)
- The written proof is in [`proofs/open-problems-solved/cecchin-dianetti-2026-closed-loop-selection/PROOF.md`](proofs/open-problems-solved/cecchin-dianetti-2026-closed-loop-selection/PROOF.md).

### (e) Open invitation for correction
If our reading of the passage is wrong, or a correction of it exists, please tell us with the exact reference.

---

## 13. Pricing with budgets: equilibria that do not maximise welfare under the budgets (`finster-goldberg-lock-2025-efficiency`)

### (a) Published statement
- S. Finster, P. W. Goldberg and E. Lock, "Competitive and revenue-optimal pricing with budgets", Theoretical Economics 20 (2025), 1135-1153, 10.3982/TE5913, Proposition 4, p.1144: "A market outcome is a competitive equilibrium if and only if it is constrained efficient." The valuations are assumed "concave and monotone increasing" (p.1142), and p.1140 says that competitive equilibrium is constrained efficient "irrespective of the valuation".

### (b) Our result
The statement does not hold at that generality. Take two goods with a supply of one unit each, two buyers with budget 1 each, and values 100 min(x1/2, x2) and 10 min(x1, x2/2), where x1 and x2 are the quantities of the two goods. Then prices (1,1) give a competitive equilibrium with welfare 110/3, while prices (0, 5/2) give a feasible outcome with welfare 42. That second outcome maximises welfare and leaves part of a priced good unsold, so it is not an equilibrium. So with weakly increasing values both directions of the statement fail. Adding (x1 + x2)/100 to both values makes them strictly increasing, and there an equilibrium is still not constrained efficient; we have not shown that the other direction fails for strictly increasing values. The proof in the article compares a buyer's equilibrium bundle with a bundle that need not be affordable at the equilibrium prices.

For linear valuations the statement holds: every competitive equilibrium is constrained efficient, and the converse holds if every good is valued by some buyer with a positive budget. The article's main theorem (Theorem 1) concerns linear valuations and is not contradicted by this example. Only Proposition 4 and the sentences that report it for general valuations are concerned. We make no claim about substitutes valuations, and none about the rest of the article.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** the definitions, both failures for weakly increasing values (`F7.weak_CE_not_CEff`, `F7.weak_CEff_not_CE`) and the first failure for strictly increasing values (`F7.strict_CE_not_CEff`), with the standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; the proof that the statement holds for linear valuations.

### (d) Lean file & verification paths
- [`proofs/disagreements/finster-goldberg-lock-2025-efficiency/F7.lean`](proofs/disagreements/finster-goldberg-lock-2025-efficiency/F7.lean) (SHA-256: `e08d9976bbe3f59aabebccd28e8864c711a86f69e5366e06e09b91d44245b665`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 28 December 2026; the search was not exhaustive. If our reading of the model or of Proposition 4 is wrong, or a correction exists, please tell us with the exact reference.

---

## 14. Common beliefs with noisy signals: an event said to be empty that is not (`awaya-krishna-2025-common-p-belief`)

### (a) Published statement
- Y. Awaya and V. Krishna, "Commonality of information and commonality of beliefs", Theoretical Economics 20 (2025), 1155-1180, 10.3982/TE6256, Theorem 2(i), p.1169, for nonconclusive signals X and Y: "For any T, if rho0 < qY < qX < rho1, then for p in (qY, qX), C^p_Y(Omega^G) = empty and C^p_X(Omega^G) = Omega+".

### (b) Our result
The statement has two halves. The second, that C^p_X(Omega^G) equals Omega+, holds. The first, that C^p_Y(Omega^G) is empty, does not hold in general. With two agents, two periods, prior 1/100 and the distributions in the file, all hypotheses hold, and for p between qY and qX the state G is common p-believed under Y whenever both agents saw two 1-signals. The argument in the article relies on Lemma B.1, which holds when one signal reveals the state but not in general.

A weaker first half is true under the same hypotheses: C^p_Y(Omega^G) is strictly smaller than C^p_X(Omega^G) = Omega+. Only the emptiness claim of Theorem 2(i), and the matching part (ii) of Proposition 4.1, are concerned. Theorem 1, which treats conclusive signals, is not contradicted, and neither is the abstract. We make no claim about the rest of the article.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that the example satisfies the hypotheses, and that C^p_Y(Omega^G) is not empty at one p between qY and qX (`F4.common_Y_nonempty`, `F4.theorem2i_false`), with the standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; that the same holds for every p in the interval; that the second half holds; the proof of the weaker first half.

### (d) Lean file & verification paths
- [`proofs/disagreements/awaya-krishna-2025-common-p-belief/F4.lean`](proofs/disagreements/awaya-krishna-2025-common-p-belief/F4.lean) (SHA-256: `9aa801cc48f3912352630b4ca51af1cb77ad08baaf50b16057b23880d5bbc695`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 28 December 2026; the search was not exhaustive. A working paper with more general signals on SSRN (4114760) was not compared. If our reading of the model or of Theorem 2 is wrong, or a correction exists, please tell us with the exact reference.

---

## 15. Saving under quantile preferences: a closed form with the wrong quantile (`decastro-galvao-nunes-2025-theorem-a30`)

### (a) Published statement
- L. de Castro, A. F. Galvao and D. Nunes, "Dynamic economics with quantile preferences", Theoretical Economics 20 (2025), 353-425, 10.3982/TE5454, Theorem A.30, p.409: for relative risk aversion gamma > 1, with 0 < Q*_{1-tau}[w|z] <= z~ and beta z~^{1-gamma} < 1, the function vbar(x,z) = (xz)^{1-gamma} [1 + R*(z)]^gamma / (1-gamma) "is a fixed point of the transformation M defined in (21)", with the policy and consumption growth built from R*. Here R* is a series computed from the right-continuous quantile Q*_{1-tau} of the return w.

### (b) Our result
The statement does not hold as printed. With gamma = 2, discount factor 1/2, tau = 1/4 and returns independent and uniform on [1/3, 23/9], the printed formula gives vbar(1,1) = -4, while the right side of the Bellman equation equals -25/4. The printed policy does not maximise that right side either. In a second example that meets the same hypotheses, the series that defines R* diverges. In the proof, a quantile of a decreasing function is taken at the wrong level, and one inequality used for convergence points the wrong way.

With Q_tau[w|z] in place of Q*_{1-tau}[w|z], and a positive lower bound z0 on Q_tau with beta z0^{1-gamma} < 1 in place of the upper bound, the value function, policy and consumption growth formulas hold; we prove this on paper. The formula with Q_tau is not new: it appears in Daniel Nunes's doctoral thesis at IMPA (October 2022), Theorem 2.2.3, under a differently worded convergence condition that we have not assessed.

What is concerned is Theorem A.30 and what Theorem 4.7 takes from it for gamma > 1. With the corrected formula the conclusions of Theorem 4.7 for gamma > 1 hold (on paper; part 2 with the article's condition beta z~ < 1, where z~ is read as an upper bound on Q_tau, kept in addition to z0). We make no claim about the cases gamma <= 1 or about the general theory of the article.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that the first example meets the hypotheses, that the printed vbar is not a fixed point and the printed policy does not maximise the right side of the Bellman equation (`F10.theoremA30_false`, `F10.ex_policy_not_optimal`), and that the second example meets the hypotheses and its series diverges (`F10.ex2_assumptions`, `F10.ex2_not_summable`), with the standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; the corrected theorem; the remarks on Theorem 4.7 and on the steps of the proof.

### (d) Lean file & verification paths
- [`proofs/disagreements/decastro-galvao-nunes-2025-theorem-a30/F10.lean`](proofs/disagreements/decastro-galvao-nunes-2025-theorem-a30/F10.lean) (SHA-256: `64e0f1093c2fdff8d5cb6700977c0450b9619aa84396b56e68f72607603dcb7e`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 28 December 2026; the search was not exhaustive. The working paper SSRN 4108230 was not opened (SSRN shows a bot check) and is not compared. If our reading of the definitions or of Theorem A.30 is wrong, or a correction exists, please tell us with the exact reference.

---

## 16. Serial dictatorship with an accessible constraint: the outcome need not be efficient (`imamura-kawase-2025-theorem-2`)

### (a) Published statement
- K. Imamura and Y. Kawase, "Efficient and strategy-proof mechanism under general constraints", Theoretical Economics 20 (2025), 481-509, 10.3982/TE6039, Theorem 2, p.491: "If one school s* has an accessible constraint F_s* and each of the other schools s in S \ {s*} has a capacity constraint F_s = {X subset of I : |X| <= q_s}, then Algorithm 2 satisfies PE, IR, and GSP."

### (b) Our result
The Pareto efficiency (PE) part does not hold. Take students 1, 2, 3, a school s* whose feasible sets are the empty set, {1}, {2}, {2,3} and {1,2,3} (an accessible family), and a school t with one seat. All prefer s* to being unmatched, and being unmatched to t. With the order (1,2,3), Algorithm 2 places only student 1 at s*, although placing all three there is feasible and better for students 2 and 3. The step of the proof that says a student can still choose the school they have in the dominating matching does not follow.

Only this part of Theorem 2, and statements resting on it, are concerned: the sentences in the abstract and introduction that report it, and the sufficiency half of the summary on p.494 (accessibility as necessary and sufficient when at most one school lacks a capacity constraint), which is left without this proof. Individual rationality and group strategy-proofness hold by short paper arguments. Theorem 2 holds in full if F_s* is also augmentable: for feasible sets A properly contained in B, some student in B but not in A can be added to A. We have not determined whether some other mechanism is efficient, individually rational and group strategy-proof on the whole class of Theorem 2, and we claim nothing against the article's other theorems.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that the example satisfies the hypotheses, that the outcome of Algorithm 2 is not Pareto efficient (`D13.theorem2PE_false`, `D13.theorem2_false`), and that Pareto efficiency holds under augmentability (`D13.repair_paretoEfficient`), with the standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; individual rationality and group strategy-proofness.

### (d) Lean file & verification paths
- [`proofs/disagreements/imamura-kawase-2025-theorem-2/D13.lean`](proofs/disagreements/imamura-kawase-2025-theorem-2/D13.lean) (SHA-256: `22e5f7dfe7269b928b100600628d25877689f9cb9bf007c1e76a60b784c6e133`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 28 December 2026; the search was not exhaustive. The working paper SSRN 4844451 and the EC '24 extended abstract were not opened and are not compared. If our reading of the definitions, of Algorithm 2 or of Theorem 2 is wrong, or a correction exists, please tell us with the exact reference.

---

## 17. Shadow banking: at high liquidity requirements the printed equilibrium is not an equilibrium (`liu-he-xie-2025-existence`)

### (a) Published statement
- Z. Liu, P. He and C. Xie, "In the shadow of shadow banking: A liquidity perspective", Theoretical Economics 20 (2025), 131-168, 10.3982/TE5712, Proposition 1, parts (ii) and (iii), p.145: below a threshold of the liquidity requirement consumers hold only bank deposits, above it shadow banks coexist with commercial banks, and both regimes are given with formulas for the equilibrium, including the private market return d12.

### (b) Our result
Parts (ii) and (iii) do not hold as printed. Take probability of being impatient 1/2, long return 2, a share 1/4 of shadow securities that can be sold, and utility -1/c. For every liquidity requirement above 2/3 there is no equilibrium in the sense of the article's Definition 1 with d12 at least 1, which the article says must hold (pp.137 and 139). At requirement 1, for example, market clearing forces the share of deposits to be 1/(2 d12 + 1), at most 1/3, and a consumer then does better by depositing everything. So the printed formulas cannot describe an equilibrium there: they give d12 below 1, and for requirements above about 0.814 also a long deposit rate below 1, which the banks' problem (5) rules out. The proof does not check these two constraints.

Even without the condition d12 at least 1, which is not listed in Definition 1 itself, there is no equilibrium for high requirements.

The article also says that all agents can store goods. If patient consumers may store goods when d12 = 1, which Definition 1 (iii) does not provide for because it requires the private market to clear with equality, then an equilibrium does exist in this example. It is not the printed one. For that reason we do not dispute the sentence "there is always a unique equilibrium" (p.145) here.

Parts (ii) and (iii) hold if one adds that the printed solution has d12 at least 1, and speaks of equilibria in which the requirement binds (on paper). The optimal liquidity requirement of Proposition 4 lies where the printed solution is an equilibrium, so this example does not affect it (on paper). Other results that use the printed solution at high requirements, including parts of Propositions 2 and 3, rest on it; we have not examined whether their conclusions hold there.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that there is no equilibrium with d12 at least 1 for any requirement above 2/3 (`A23.no_equilibrium`); that no allocation meets the constraints, consumer optimality and market clearing for requirements in [19/20, 1] even without that condition (`A23.no_candidate_high`); that the existence claim of Proposition 1 therefore fails (`A23.proposition1_false`); and that with storage the printed formulas still fail (`A23.proposition1_storage_false`). Standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; the value 0.814; the repair and the remark on Proposition 4.

### (d) Lean file & verification paths
- [`proofs/disagreements/liu-he-xie-2025-existence/A23.lean`](proofs/disagreements/liu-he-xie-2025-existence/A23.lean) (SHA-256: `4cf3386a372e8135df8b2fc978921bc052cd8ba76491de8f2716fec6e44f95b2`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 28 December 2026; the search was not exhaustive. A working paper on SSRN (abstract 3243447) was not read and is not compared. If our reading of Definition 1 or of Proposition 1 is wrong, or a correction exists, please tell us with the exact reference.

---

## 18. A finiteness claim that fails: trading costs near zero (`scheinkman-xiong-2003-prop4-finite-derivatives`)

### (a) Published statement
- J. A. Scheinkman and W. Xiong, "Overconfidence and Speculative Bubbles", Journal of Political Economy 111 (2003), 1183-1219, 10.1086/378531, Proposition 4, pp.1204-1205: "As c → 0, dk*/dc → ∞, but the derivatives of b, q(x), and η(x) are always finite."

### (b) Our result
The part after "but" does not hold, for any parameter value of the model. Here c is the trading cost, k* the trading barrier, b the bubble at the trading point, q(x) the value of the resale option and η(x) the extra volatility component. At any fixed difference in beliefs x ≤ 0, the derivatives of q(x) and η(x) with respect to c, and also the derivative of b, tend to minus infinity as c goes to zero. For instance, dq(x)/dc = −h(x)/[h(k*) − h(−k*)], where h is the article's function of Proposition 2, and k* tends to 0, so the denominator vanishes. The article's own proof displays dη(x)/dc and says that it is finite as c → 0 (p.1217); the display is correct, but its denominator also goes to zero.

The quantities themselves stay continuous in c. The first half of the sentence, dk*/dc → ∞, is right. We do not dispute the existence of the equilibrium or the direction of the comparative statics, and we have not checked the article's economic conclusion that a transaction tax has a limited effect on the size of the bubble: an infinite slope at c = 0 does not say how large the effect of a given cost is. The clause on p.1206 that the bubble falls "at a limited rate even near c = 0" rests on the same sentence.

A repair: say that the derivatives tend to minus infinity while b, q(x) and η(x) remain continuous at c = 0 (on paper; the continuity and the limits are what Lean checks).

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that for every parameter value and every solution h of Proposition 2 the derivatives of b, q(x) and η(x) tend to minus infinity, are not bounded near c = 0 and have no one-sided value at c = 0 (`SX4.sentence_false`, `SX4.blows_b`, `SX4.blows_q`, `SX4.blows_eta`); that the three quantities are continuous at c = 0; that dk*/dc tends to infinity (`SX4.dkstar_tendsto`); and that such an h exists (`SX4.exists_h`). Standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says. The monotonicity statements of Proposition 4 were not proved.

### (d) Lean file & verification paths
- [`proofs/disagreements/scheinkman-xiong-2003-prop4-finite-derivatives/SX4.lean`](proofs/disagreements/scheinkman-xiong-2003-prop4-finite-derivatives/SX4.lean) (SHA-256: `e3e4fb1ed5f4904349d32e110f6ae436082cbadc6dccc093b901cf6a4b7a83a3`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
The text compared is the typeset journal pages in an author's copy. We found no published correction on 28 December 2026; the search was not exhaustive. If our reading of Proposition 4 is wrong, or a correction exists, please tell us with the exact reference.

---

## 19. Existence of a preferred-habitat equilibrium needs a further condition (`vayanos-vila-2021-thm1-existence`)

### (a) Published statement
- D. Vayanos and J.-L. Vila, "A Preferred-Habitat Model of the Term Structure of Interest Rates", Econometrica 89 (2021), 77-112, 10.3982/ECTA17440, Theorem 1, p.96, for one demand factor, exponential demand functions, infinite maximum maturity and large δθ: "An equilibrium exists under either of the sufficient conditions" κβ close to zero, or δα(δα + κr)(δα + κβ) > 2aθσrσβ.

### (b) Our result
The statement does not hold without a further condition. Take δα = κr = σr = σβ = θ = a = 1, θ₀ = 0, α = 10⁻⁶, any κβ in (0, 0.01] and any δθ ≥ 1000. There is then no equilibrium of the affine form the article studies: any bond loadings that solve the equations for them grow so fast that the integral defining the constant term of bond prices, equation (42), diverges. These parameters are chosen for the proof and are not estimates.

The article states on p.83 that it restricts the demand functions so that integrals involving them are well defined. The example satisfies that assumption; the integral that fails also involves the equilibrium price coefficients, and the existence proof checks convergence of the integrals in the matrix M only. A reader may hold that convergence of every integral is meant as an implicit condition; the theorem does not state it.

The article's calibration uses a maximum maturity of 30 years, so all its integrals are over a finite range: this example does not touch it. The equations for the bond loadings are not disputed. On paper, adding the condition b² < (2δα/9)(δα + 3κβ) when κβ < δα/3, where b = aθσrσβ/(δα(δα + κr)), together with convergence of ∫|θ₀A|, gives existence; this relies on the article's own construction of M, which we have not re-verified.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that there is no equilibrium in the example (`VV1.no_equilibrium`), also when the integrals are read as limits (`VV1.no_equilibrium_all_improper`), and that the existence claim fails under each of the two conditions (`VV1.theorem1_small_kappa_false`, `VV1.theorem1_product_false`). Equilibrium means here the article's equations (36), (37), (41) and (42) with affine bond prices. Standard axioms only.
- **Stays on paper:** that these equations and the Lean definitions say what the article says; the arbitrageurs' optimisation and market clearing; the added condition.

### (d) Lean file & verification paths
- [`proofs/disagreements/vayanos-vila-2021-thm1-existence/VV1.lean`](proofs/disagreements/vayanos-vila-2021-thm1-existence/VV1.lean) (SHA-256: `415524177d035aa387abec36628a77b7fa835d03e8099f92c3044d50db2973b8`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We read the published article, the authors' full version and the 2023 corrigendum, which does not change the theorem. The journal's online appendix was not opened. We found no other correction on 28 December 2026; the search was not exhaustive. If our reading of Theorem 1 or of what an equilibrium requires is wrong, or a correction exists, please tell us with the exact reference.

---

## 20. A uniqueness claim that needs bounded marginal reputation (`benabou-tirole-2006-prop1-uniqueness`)

### (a) Published statement
- R. Bénabou and J. Tirole, "Incentives and Prosocial Behavior", American Economic Review 96 (2006), 1652-1678, 10.1257/aer.96.5.1652, Proposition 1, p.1661, when all agents have the same image concern: "There is a unique (differentiable-reputation) equilibrium".

### (b) Our result
Uniqueness does not hold as printed. Fix the incentive level y and let μ be the net reputational coefficient, μ = μ̄a ρ(y) − μ̄y χ(y) in the article's notation. When μ is not zero, every constant ζ with ζ/μ ≥ 0 gives an equilibrium with differentiable reputations, in which the contribution a solves a − ζ e^(−a/μ) = (va + y vy)/k + μ. Each agent's problem is strictly concave with one solution and beliefs follow Bayes' rule. The article's formula (12) is the case ζ = 0 and is correct as an equilibrium. It is the only equilibrium with bounded marginal reputation.

The article's proof (p.1674) finds the same family and discards the nonzero constants because the objective "is not globally concave and is actually maximized at a = ±∞". That is right when ζ/μ < 0 and not when ζ/μ > 0. Adding "with bounded marginal reputation" (or "linear-reputation") to the proposition makes it correct. The article says on p.1660 that its normal specification is a local approximation consistent with linear preferences; a reader may take this to intend the linear equilibrium, but Proposition 1 asks only for differentiability.

The properties of formula (12), and the article's results on crowding out derived from it, are not disputed for that equilibrium.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that formula (12) is an equilibrium (`BT1.formula12_is_equilibrium`); that each ζ with ζ/μ ≥ 0 gives an equilibrium, with different contributions for every type (`BT1.continuum`); that uniqueness therefore fails (`BT1.proposition1_false`); and that bounded marginal reputation restores it (`BT1.proposition1_repaired`). Standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; that there are no equilibria other than those with ζ/μ ≥ 0.

### (d) Lean file & verification paths
- [`proofs/disagreements/benabou-tirole-2006-prop1-uniqueness/BT1.lean`](proofs/disagreements/benabou-tirole-2006-prop1-uniqueness/BT1.lean) (SHA-256: `8e28a7894a0fa87bd5867f3dfd3ae237ec2427bf2b69da6b230231ca99ba4927`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We read the published article in an author's copy. We found no published correction on 28 December 2026; the search was not exhaustive. If our reading of Proposition 1 or of its equilibrium concept is wrong, or a correction exists, please tell us with the exact reference.

---

## 21. An effort bound that does not hold under the stated assumptions (`levin-2003-thm7-effort-bound`)

### (a) Published statement
- J. Levin, "Relational Incentive Contracts", American Economic Review 93 (2003), 835-857, 10.1257/000282803322157115, Theorem 7, p.846: an optimal termination contract "specifies some e ≤ e^FB and a threshold ŷ".

### (b) Our result
The bound on effort does not hold as printed. Take output y = (27/5)z with z in [0, 1] of density 1 − e + 2ez, cost e²/2 + e/10 for effort e in [0, 9/10], joint outside payoff 27/10 and discount factor δ = 24624000/24648479. The stated assumptions hold and first best effort is 4/5. Contracts that never ask for more than 4/5 give a joint surplus of at most 27/10 + 7/50. A termination contract with effort 17/20 gives 27/10 + 24479/143200, which is more. An optimal contract exists, and every optimal one has effort above 4/5 in its first period.

The reason is that near first best a little more effort costs little surplus and can make a bad output, and so a costly separation, less likely. The proof in the author's secondary appendix (p.4) states the bound in one sentence, from the monotone likelihood ratio property, which fixes the cut-off form for a given effort but does not compare efforts.

The rest of the theorem, that a termination contract attains the optimum and takes a one-step form, is not disputed. The example uses a discount factor close to one, and we did not look for the smallest one. Deleting "e ≤ e^FB" leaves a statement this example does not contradict. The author's published correction of the salary formula in the same theorem concerns a different point.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that the example meets the assumptions (`LV7.ex_assumptions`), the bound for efforts up to 4/5 (`LV7.low_effort_bound`), the better contract (`LV7.better_printed_form`), existence of an optimum (`LV7.exists_optimal`), that every optimal contract has first period effort above 4/5 (`LV7.optimal_effort_above_first_best`), and so that the bound fails (`LV7.theorem7_effort_bound_false`). Standard axioms only.
- **Stays on paper:** Lean uses the recursive conditions that the secondary appendix states as equivalent to self-enforcement, not the repeated game itself; that equivalence, and that the Lean definitions say what the article says.

### (d) Lean file & verification paths
- [`proofs/disagreements/levin-2003-thm7-effort-bound/LV7.lean`](proofs/disagreements/levin-2003-thm7-effort-bound/LV7.lean) (SHA-256: `86a9203231cdfe0914d7d775e387bf9e240812df558689c265d78a6db8641cac`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We read the published article and the secondary appendix in the author's copies. We found no published correction of the effort bound on 28 December 2026; the search was not exhaustive. If our reading of Theorem 7 or its assumptions is wrong, or a correction exists, please tell us with the exact reference.

---

## 22. A necessity claim that fails: two types with the same preferences (`athey-2002-prop2i-necessity`)

### (a) Published statement
- S. Athey, "Monotone Comparative Statics under Uncertainty", Quarterly Journal of Economics 117 (2002), 187-223, 10.1162/003355302753399481, Proposition 2, case (i), p.204: for v ≥ 0 with a constant zero set, log-supermodularity of v and weak single crossing of the densities h "are a MPSC" (a minimal pair of sufficient conditions, Definition 4, p.199) for the conclusion that the optimal choice is nondecreasing in the type and in the constraint set. By Definition 4(i) this says in particular that log-supermodularity of v is necessary for the conclusion to hold for all such densities.

### (b) Our result
That necessity does not hold as printed. Take states s in [0, 1] with Lebesgue measure, two types, v(s,0) = 1 + 2s and v(s,1) = 2 + s. Then v(s,0) = 2 v(s,1) − 3, and a density integrates to one, so both types rank all choices in the same way. The conclusion therefore holds for every family of densities, although v is not log-supermodular.

The reason is that log-supermodularity is lost when a constant is added to one type's utility, while the choices are not changed. The article's necessity argument goes through its Lemma 5, where the function facing v may be any single crossing function; a difference of two densities always integrates to zero. If h could be any nonnegative weight the example would not apply, but the article takes h(·;x) to be a probability density (p.203).

Sufficiency of the two conditions, which is what an application uses to predict the direction of a choice, is not disputed. We did not examine necessity of the condition on h, or cases (ii) and (iii). The smallest correction is to claim sufficiency only in case (i).

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that the conclusion holds for the example and every family of densities (`ATH2.condC_every_family`), that v is not log-supermodular, also almost everywhere (`ATH2.not_logSpmAE`), and so that the necessity claim and the equivalence of Definition 4(i) fail (`ATH2.printedNecessity_false`, `ATH2.minimalPair_i_false`). Standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says. Sufficiency is not in the Lean file.

### (d) Lean file & verification paths
- [`proofs/disagreements/athey-2002-prop2i-necessity/ATH2.lean`](proofs/disagreements/athey-2002-prop2i-necessity/ATH2.lean) (SHA-256: `6a5673fc467553cd770a42de4c3eb076daaf56a242b9ff3c767af13a34de1dc5`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We read the published article as deposited in Harvard DASH. We found no published correction on 28 December 2026: the Crossref record lists none, a web search found none, and the author's Stanford publication page shows no notice. The publisher's article page could not be read, so notices there were not checked. If our reading of Proposition 2 or Definition 4 is wrong, or a correction exists, please tell us with the exact reference.

---

## 23. A bound between two identical agents that fails (`budish-che-kojima-milgrom-2013-cor4`)

### (a) Published statement
- E. Budish, Y.-K. Che, F. Kojima and P. Milgrom, "Designing Random Allocation Mechanisms: Theory and Applications", American Economic Review 103 (2013), 585-623, 10.1257/aer.103.2.585, Corollary 4, p.613: for agents with identical utility functions and an expected assignment satisfying ex ante equal treatment of equals, some implementing lottery keeps "the difference between i's utility under her pure assignment and her utility under j's pure assignment" at most "her maximum single-unit utility difference at X".

### (b) Our result
The bound does not hold as printed. There is a four-agent, five-object economy, each agent receiving one object, in which the implementing lottery is unique, both maximum differences equal 1, and with probability 1/10 the difference between the two identical agents is 9/5. It also fails for an equilibrium of the article's generalized pseudo-market mechanism (6/5 against 1), which is the use the article suggests on p.614.

The article calls the corollary immediate from Theorem 9. Theorem 9 compares each agent's realised utility with her own expected utility, so it gives the sum of the two agents' maximum differences as a bound, and no factor below 2 times one of them will do. Theorem 9 itself is not disputed, and ex post envy between identical agents remains bounded.

In the example each agent receives one object, a case in which the article notes that the bound of Theorem 9 is vacuous; giving both identical agents a further sure object of equal value leaves the difference and both bounds unchanged, so demand for several objects does not remove the example (on paper). If the two agents had the same expected bundle, not only the same expected utility, the printed bound would hold (on paper); the article defines equal treatment by indifference.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that Corollary 4 fails (`BCKM4.corollaryFour_false`), that no factor below 2 works (`BCKM4.sharpness`), the pseudo-market example (`BCKM4.pseudoMarket_counterexample`), and that Theorem 9's conclusion, taken as a hypothesis, gives the sum of the two differences (`BCKM4.repaired_corollary_of_Theorem9`). Standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; Theorem 9 itself; the two remarks above.

### (d) Lean file & verification paths
- [`proofs/disagreements/budish-che-kojima-milgrom-2013-cor4/BCKM4.lean`](proofs/disagreements/budish-che-kojima-milgrom-2013-cor4/BCKM4.lean) (SHA-256: `a96a48e9fb8ac6f386532d0fbc18a9f4f09260fe17983ff663c55524d8ac3196`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We read the published article in an author's copy. We found no published correction on 28 December 2026: the journal's article page and the Crossref record show none. The search was not exhaustive. If our reading of Corollary 4 or of its definitions is wrong, or a correction exists, please tell us with the exact reference.

---

## 24. More connected neighbors who act more often (`galeotti-et-al-network-games-prop5`)

### (a) Published statement
- A. Galeotti, S. Goyal, M. O. Jackson, F. Vega-Redondo and L. Yariv, "Network Games", Review of Economic Studies 77 (2010), 218-244, 10.1111/j.1467-937X.2009.00570.x, Proposition 5, p.235, for binary network games of substitutes where P dominates P′: "If P dominates P′, then t ≥ t′. However, for the threshold degree type t the probability that a neighbour chooses 1 is lower under P."

### (b) Our result
The second sentence does not hold as stated. Let action 1 pay g(m), where m is the number of neighbors who choose 1 and g = 4, −1, −2, −21/10, −10, −11, and so on, and let action 0 pay 0. Let all neighbors of a player have one common degree, with a law that does not depend on the player's own degree: under P′ it is 2 or 3 with probabilities 50/57 and 7/57, under P it is 3 or 4 with probabilities 13/20 and 7/20. This meets the article's definitions, and P dominates P′. Each game has one symmetric equilibrium. The threshold rises from 2 to 3, and the probability that a neighbor of the threshold player chooses 1 rises from 10/19 to 13/20.

The article's proof (pp.241-242) argues t ≥ t′ and does not treat the second sentence. The second sentence holds, weakly, if the neighbors' degrees are independent. The class in section 5.1 asks only for negative neighbor affiliation, which allows dependent degrees; the discussion on p.236 notes that such dependence complicates matters but still states the lower probability for the threshold player. The first sentence of the proposition is not disputed here, and neither is Proposition 6, which assumes independence.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** the example, with uniqueness among all symmetric mixed strategies (`NG5.counterexample`), that the second sentence therefore fails (`NG5.prop5_second_sentence_false`), and that it holds under independent neighbor degrees, taking t′ ≤ t as given (`NG5.repaired_independent`). Standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says. The beliefs in Lean are conditional laws; that finite networks produce them is argued on paper only and is not needed for the article's definitions.

### (d) Lean file & verification paths
- [`proofs/disagreements/galeotti-et-al-network-games-prop5/NG5.lean`](proofs/disagreements/galeotti-et-al-network-games-prop5/NG5.lean) (SHA-256: `6509c6d31b62a3e76a1044d80a880a4c33f55e586a33dbc88fbd3f8a036453a7`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We read the published journal article. We found no published correction on 28 December 2026: the publisher's article page showed no notice and the Crossref record lists none. The search was not exhaustive. If our reading of Proposition 5 or of its definitions is wrong, or a correction exists, please tell us with the exact reference.

---

## 25. Knowing what others know can be worth less when they know more (`hellwig-veldkamp-2009-prop1`)

### (a) Published statement
- C. Hellwig and L. Veldkamp, "Knowing What Others Know: Coordination Motives in Information Acquisition", Review of Economic Studies 76 (2009), 223-251, 10.1111/j.1467-937X.2008.00515.x, Proposition 1, the article's main result: when χ is more informative than χ′ and µ leads to more information acquisition than µ′, "the value of additional information is increasing in the information acquisition of other agents" if decisions are complementary (r > 0), and decreasing if they are substitutes (r < 0). The wording was read on the publisher's site; the displayed equations were read in the authors' draft of 12 March 2008.

### (b) Our result
The proposition does not hold as stated for r > 0 or r < 0, also with weak inequalities. Take two public signals of equal precision. An agent holds the first and may add the second; the others move from holding the second only to holding both. The agent's value of the second signal falls from 25/24 to 2/3 when r = 1/2, and rises from 1/24 to 2/27 when r = −1/2. When the others learn the first signal too, their price depends less on the part the agent can still learn.

The proof in appendix A.4 uses that "sums and products of positive definite matrices are positive definite". That is true of sums and not of products, so the signs of the factors do not give the sign of the difference.

The inequalities do hold, weakly, when the others choose between the agent's own two information sets. This is the setting of the multiplicity argument in section 1.3.1, so that argument is not disputed here. The proposition itself asks only that χ be more informative than χ′ and µ than µ′, and the article says it covers arbitrary combinations of public and private information. The case r = 0 is correct, and on paper so is the case where all signals are private. We have not examined Proposition 2 or the price-setting results.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that the four statements (strict and weak, complements and substitutes) are false (`HV1.prop1_complements_false`, `HV1.prop1_substitutes_false`, `HV1.prop1_complements_weak_false`, `HV1.prop1_substitutes_weak_false`); the values above, with uniqueness of the linear equilibrium in each case; a second example with a private signal where the agent holds nothing (`HV1.prop1_false_by_example2`); and the weak inequalities when the others choose between the agent's two sets (`HV1.value_monotone`). Standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; averaging over a continuum of agents; uniqueness beyond linear pricing rules; the case of private signals only.

### (d) Lean file & verification paths
- [`proofs/disagreements/hellwig-veldkamp-2009-prop1/HV1.lean`](proofs/disagreements/hellwig-veldkamp-2009-prop1/HV1.lean) (SHA-256: `fa8066c8fe7ee0f150994c80bf9e34feb7fa9648321c1035a80d95a1a2297a62`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 29 December 2026: the publisher's article page showed no notice, the Crossref record lists none, and web searches found none. The search was not exhaustive. We could not obtain Veldkamp's 2011 textbook, so we do not know how it states the result. If our reading of Proposition 1 is wrong, or a correction exists, please tell us with the exact reference.

---

## 26. Two comparative statics results that fail with three actions (`matejka-mckay-2015-prop3-prop5`)

### (a) Published statement
- F. Matějka and A. McKay, "Rational Inattention to Discrete Choices: A New Foundation for the Multinomial Logit Model", American Economic Review 105 (2015), 272-298, 10.1257/aer.20130047.
- Proposition 3, p.289: when action 1 is improved in the prior (v̂1 ≥ v1 always, strictly on a set of positive measure, other payoffs unchanged), its unconditional probability does not fall, and rises strictly if it was strictly between 0 and 1.
- Proposition 5, p.291: when probability mass is moved so that the payoffs of actions 1 and 2 coincide more often, the sum of their unconditional probabilities falls strictly.

### (b) Our result
Both are false as stated with three actions.

In a three-state example, raising the payoff of action 1 in one state lowers its unconditional probability from 1614401/3129585 to 39863084/77495015, although it was strictly between 0 and 1. It still falls when the payoff is also raised slightly in the other two states. The article's sentence before the proposition, that the improved action is then chosen with a higher probability in all states of the world, fails with it.

In a second example, moving mass as Proposition 5 prescribes raises the sum of the two probabilities from 4/5 to 33/40.

The proofs in the online appendix show that a component, or a sum of components, of the gradient of the objective has a definite sign, and conclude that the corresponding probability, or sum, moves the same way. With three actions the other components of the gradient change too, and the conclusion does not follow.

The logit form of the choice probabilities is not disputed. Proposition 3 holds with two actions, and for an improvement of the same size in every state, the case the section's introduction speaks of as a change in the level of payoffs; the statement of the proposition is wider.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** that Proposition 3 fails (`MM35.proposition3_false`), also when the action is strictly better in every state (`MM35.proposition3_every_state_false`), with a falling conditional probability (`MM35.proposition3_conditional_falls`); that Proposition 5 fails (`MM35.proposition5_false`); and that Proposition 3 holds with two actions and for a common shift (`MM35.repair_two_actions`, `MM35.repair_common_shift`). Finite sets of states; standard axioms only.
- **Stays on paper:** that the Lean definitions say what the article says; the article's reduction from signals to choice probabilities (Corollary 1); the remark on the proofs.

### (d) Lean file & verification paths
- [`proofs/disagreements/matejka-mckay-2015-prop3-prop5/MM35.lean`](proofs/disagreements/matejka-mckay-2015-prop3-prop5/MM35.lean) (SHA-256: `75e6a12821db11153cb2e1f48201620b383545b40844fd95f6233f128dec5c6e`)
- The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We read the published article and the journal's online appendix. We found no published correction on 29 December 2026: the journal's article page showed none and the Crossref record lists none. The search was not exhaustive. If our reading of Proposition 3 or 5 is wrong, or a correction exists, please tell us with the exact reference.

---

## 27. When loyal customers lower the price they pay (`rochet-tirole-2003-captive-buyers`)

### (a) Published statement
- J.-C. Rochet and J. Tirole, "Platform Competition in Two-Sided Markets", Journal of the European Economic Association 1(4) (2003), 990-1029, 10.1162/154247603322493212, Proposition 5(2), p.1008: "The same result holds under competition between associations, except that the comparative statics with respect to captive buyers requires a regularity condition." For captive buyers the result referred to is that the seller price decreases and the buyer price moves in the opposite direction.
- The regularity condition is defined on p.1023: the authors "postulate that dpsi/dpB > 0", where psi = 0 is the equation of the equilibrium buyer price pB.
- The wording was read on the publisher's site and agrees with the authors' working paper of 13 December 2002, where the proof and the model were checked.

### (b) Our result
The statement about captive buyers does not hold as stated. Under the paper's regularity condition the buyer price moves with the sign of 2σ − 1, where σ is the buyers' singlehoming index. The printed direction holds for σ > 1/2 and is reversed for σ < 1/2. The last line of the printed proof reduces to (−λ0/(d + θ))(2σ − 1) < 0, which needs σ > 1/2; this is not assumed.

In an example from the paper's own Hotelling model, with δ/Δ = 3/2 and σ = 2/5, adding a captive mass of 5/99 per platform moves the buyer price from 1/2 to 16/33 and the seller price from 1/2 to 17/33.

The two opposing effects that the authors describe are right. Which of them is larger depends on σ. The monopoly and marquee-buyer results are not disputed and were not examined.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** the sign formula for general differentiable demands (`RT5.sign_price`), the printed direction when σ > 1/2 (`RT5.printed_direction`), and the example with all the stated assumptions, where no other buyer price gives a platform more volume (`RT5.counterexample`, `RT5.not_prop52_captive`). Only the standard axioms are used.
- **Stays on paper:** that the Lean definitions say what the paper says; that the first-order condition is necessary for equilibrium in general; uniqueness of the equilibrium and asymmetric equilibria.

### (d) Lean file & verification paths
- [`proofs/disagreements/rochet-tirole-2003-captive-buyers/RT5.lean`](proofs/disagreements/rochet-tirole-2003-captive-buyers/RT5.lean) (SHA-256: `0dbaa2e995634c236ac9c6a4ff26853e430faaa8be5cee7aa543364e36156771`). The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 29 December 2026. The search was not exhaustive. If our reading of Proposition 5(2) is wrong, or a correction exists, please tell us with the exact reference.

---

## 28. Which banks fail when the money centre closes (`freixas-parigi-rochet-2000-too-big-to-fail`)

### (a) Published statement
- X. Freixas, B. Parigi and J.-C. Rochet, "Systemic Risk, Interbank Relations, and Liquidity Provision by the Central Bank", Journal of Money, Credit and Banking 32(3) (2000), 611-638, 10.2307/2601198, Proposition 6, p.628: "(i) If λ > α(1/D0 − 1/R), the liquidation of bank 1 triggers the liquidation of all other banks (too-big-to-fail); (ii) If λ < 2α/D0, liquidation of banks 2 or 3 does not trigger the liquidation of any of the other two banks."
- Bank 1 is the money centre. λ is the share of depositors who consume elsewhere, α the early liquidation value of a unit, D0 the early withdrawal payment and R the later return.

### (b) Our result
Neither part holds as printed.

(i) Take α = 1/2, D0 = 1, R = 2 and λ = 13/50, above the printed threshold 1/4. After the money centre is closed, the two other banks can both keep their depositors: each deposit is worth 48/37 > D0 by the balance sheet equation (13). It stays above D0 (32/29) if the symmetric form, equation (16), is used instead.

(ii) Take α = 1/2, D0 = 1, R = 21/20 and λ = 1/2, below the printed bound 1. After a peripheral bank is closed, the only equilibrium is a run on both remaining banks.

In the printed proof, the formula for D2 in (i) does not follow from equation (13) (a division by 1 − λ is missing), and the coefficient of D1 in equation (21), used for (ii), agrees with (13) only if D0 = α.

The exact conditions, with a depositor who is indifferent allowed to stay, are these. Both peripheral banks are run after the money centre closes, in every equilibrium, if and only if α(R − D0) < λD0(R − α). There is no contagion from a peripheral bank if and only if λD0/α < 2 and 1 + 3h − h(1 + h)D0/α ≥ (D0/R)(1 + 2h − h²), where h = λ/2. These conditions are ours, not the paper's.

The paper's message that the money centre is the more dangerous bank to close holds. The other propositions are not disputed.

### (c) What Lean checks vs. what stays on paper
- **Checked in Lean 4:** both counterexamples (`FPR6.example_i_robust`, `FPR6.example_i_eq16`, `FPR6.example_ii`, `FPR6.prop6i_false`, `FPR6.prop6ii_false`), the two exact conditions (`FPR6.repair_i`, `FPR6.repair_i_every`, `FPR6.repair_ii`) and the ordering of centre and periphery (`FPR6.central_harmless_imp_peripheral_harmless`). Only the standard axioms are used.
- **Stays on paper:** that the Lean definitions say what the paper says. "Triggers" is read by the paper's own test, whether everyone staying is still an equilibrium. A reading as "a run is possible" would not save the proposition: when D0 ≥ α a run of all depositors is an equilibrium for every λ, so the threshold in (i) would say nothing and (ii) would be false.

### (d) Lean file & verification paths
- [`proofs/disagreements/freixas-parigi-rochet-2000-too-big-to-fail/FPR6.lean`](proofs/disagreements/freixas-parigi-rochet-2000-too-big-to-fail/FPR6.lean) (SHA-256: `f687a365e56ed6c241092fa41941d49ba60d1c9b64badc281679fb3e71774af7`). The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction on 29 December 2026. The article was reprinted in an Oxford University Press volume (2002) and in J.-C. Rochet's book "Why Are There So Many Banking Crises?" (Princeton University Press); we have not read either reprint, so a correction there cannot be excluded. The search was not exhaustive. If our reading of Proposition 6 is wrong, or a correction exists, please tell us with the exact reference.

---

## 29. Bubbles on assets in zero supply (`werner-2014-zero-supply`)

### (a) Published statement
- Jan Werner, "Rational asset pricing bubbles and debt constraints", *Journal of Mathematical Economics* 53 (2014), 145-152, [doi:10.1016/j.jmateco.2014.05.001](https://doi.org/10.1016/j.jmateco.2014.05.001), **Theorem 3**:
  > "Suppose that all infinitely-lived assets are in zero supply. If $p$ and $\{c^i\}$ are an equilibrium under debt constraints, then $p+\epsilon$ and $\{c^i\}$ are an equilibrium, too, for every positive asset-span preserving discounted martingale $\epsilon$."
- **Version status:** the published article was read. The supply of assets is defined there as the sum of the initial portfolios of all agents.

### (b) Our result
The statement needs one more hypothesis: that each agent starts with a zero portfolio, not only that the portfolios add up to zero. The proof uses this, in the step $p_0\alpha^i_0=(p_0+\epsilon_0)\alpha^i_0=0$.

Example without it: no uncertainty, two households with endowment 1 and utility $\sum_t 2^{-t}\sqrt{c_t}$, one security that pays nothing, initial holdings $+1$ and $-1$, price $p_t=2^t$, debt bound 2. It is an equilibrium with consumption $3/2$ and $1/2$. Take $\epsilon_t=2^t$. At the price $p+\epsilon$ the first household starts with wealth 2 instead of 1 and can consume 2 in every period, so the old allocation is not an equilibrium.

With the added hypothesis the printed proof goes through, and the article's point, that there are equilibria with bubbles on assets in zero supply, stands. This is a minor omission of a hypothesis, not a fault in that conclusion.

### (c) What Lean checks vs. what stays on paper
Lean checks the example: that both households' plans are optimal at $p$, that the markets clear, that $\epsilon$ is positive, is a discounted martingale and preserves the span, and that at $p+\epsilon$ the first household can afford consumption 2 for ever under any nonnegative debt bounds. That the utility meets the article's other assumptions (strictly increasing) is immediate and not in the theorem. Lean does not check the repaired theorem.

### (d) Lean file & verification paths
- [WernerTheorem3.lean](proofs/disagreements/werner-2014-zero-supply/WernerTheorem3.lean), theorem `werner_theorem3_counterexample`; no `sorry`, standard axioms only. The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
No author has been contacted. A search found no published correction; the papers that cite the article were not read. If there is a stated convention that zero supply means zero holdings for each agent, or a correction, please open an issue.

---

## 30. Splitting market demand: the individual bundles cannot be chosen freely (`chiappori-ekeland-1999-theorem-3-1`)

### (a) Published statement
- P.-A. Chiappori and I. Ekeland, "Aggregation and Market Demand: An Exterior Differential Calculus Viewpoint", Econometrica 67(6) (1999), 1435-1457, Theorem 3.1, pp. 1445-1446, and Theorem 4.1, p. 1448.
- The theorem takes analytic aggregate demand X(p) of n goods with p·X(p) = n, any base price, any bundles x̄1, ..., x̄n that add up to X at that price, and any positive multipliers. It asserts that n strictly concave utility maximisers exist whose demands add up to X near the base price and pass through those bundles. The text after the theorem (p. 1446) says the individual demands "can be freely chosen" at that price.
- The authors' 2009 survey ("The Economics and Mathematics of Aggregation", Foundations and Trends in Microeconomics 5(1-2), Theorem 5.4, p. 87, read in the publisher's preview) states it again without a condition on the bundles.

### (b) Our result
The statement does not hold for all bundles. For every n ≥ 2 there is an analytic X satisfying all the stated conditions such that, with every bundle equal to (1/n, ..., 1/n) at prices (1, ..., 1), no such consumers exist. With two goods: two consumers who each buy (1/2, 1/2) at prices (1, 1). The bundles are positive and on the budget line. The reason is the weak axiom of revealed preference, added over consumers who all buy bundles on the same budget line.

Severity: low. What is missing is a condition on the bundles. The paper's proof chooses a matrix built from them to be invertible (p. 1444 and Appendix A, p. 1453), which amounts to linearly independent bundles; the condition does not appear in the statement. Theorem 4.1 contains Theorem 3.1 as the case of unit incomes (its "p·X(p) = 1" read as n), so it needs the same condition.

The paper's main message, that such aggregate demand can be split locally into individual demands, is not affected, since independent bundles can be chosen. We do not claim that every dependent choice fails for every X, and we have not checked the whole proof under the added condition.

### (c) What Lean checks vs. what stays on paper
- Checked in Lean 4: the counterexample for every n ≥ 2 (`ChiapporiEkelandAggregation.theorem_3_1_false`), and an example in the same file showing that the asserted decomposition can hold (two Cobb-Douglas consumers with independent bundles). Standard axioms only.
- The Lean conclusion asks less of the consumers than the theorem asserts (no analyticity, no multipliers), so its failure covers the printed one.
- Stays on paper: that the Lean definitions say what the paper says; Theorem 4.1.

### (d) Lean file & verification paths
- `proofs/disagreements/chiappori-ekeland-1999-theorem-3-1/AggregationEcta.lean` (SHA-256: `6453bb31c1312f4c36eea2026a557a722cd4456f2e1fcaf0497107e489690ab4`). The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published correction or notice on 31 December 2026. The search was not exhaustive. If our reading of the theorem is wrong, or a correction exists, please tell us with the exact reference.

---

## 31. Excess demand in incomplete markets: the corrected theorem fails when T = L (`chiappori-ekeland-1999-incomplete-markets`)

### (a) Published statement
- P.-A. Chiappori and I. Ekeland, "Disaggregation of excess demand functions in incomplete markets", Journal of Mathematical Economics 31 (1999), 111-129, Theorem 1, p. 116, as amended by their Corrigendum, Journal of Mathematical Economics 33 (2000), 531-532, which credits V. Zakalioukin and adds the assumption T ≤ L (T parameters describing the space of admissible trades, L goods).
- The theorem: given a non-degenerate analytic family Φ(θ) of K-dimensional trading spaces, an analytic excess demand Z(θ) in Φ(θ), and vectors z̄1, ..., z̄N of rank at least K in Φ at the base point adding up to Z, there are N concave analytic utilities whose demands on Φ(θ) pass through these vectors and add up to Z near the base point.
- The authors' 2009 survey (Theorem 6.1, p. 96, read in the publisher's preview) states it with the same condition T ≤ L.

### (b) Our result
The amended statement does not hold at the boundary T = L. Take K = 2 trading dimensions, L = 4 goods, T = 4, and Φ(θ) = {(x, A(θ)x)} with A(θ) the 2×2 matrix of the four parameters. There is a polynomial X with Z(θ) = (X(θ), A(θ)X(θ)), with Z non-zero and its derivative injective at 0, and two linearly independent vectors z̄1, z̄2, such that no two consumers with concave analytic utilities and analytic demands decompose Z near 0.

The reason: if z is a consumer's demand at θ, it stays the demand along a whole line of parameters through θ. So each demand is determined by functions of three variables, while aggregate demand is a function of four. The example is not explicit: a count of dimensions shows that suitable polynomials are dense.

We make no claim about T ≤ L−1, about other values of K, L or N, or about the particular asset-market examples of the paper. Theorem 2 of the paper is already withdrawn by the corrigendum. The corrigendum mentions a corrected version available on request; we have not seen it.

### (c) What Lean checks vs. what stays on paper
- Checked in Lean 4: the counterexample (`ChiapporiEkelandIncomplete.theorem_1_false`) and an example at the same Φ showing that the asserted decomposition can hold. Standard axioms only.
- Read as in the paper's introduction: each demand is the unique maximiser of the utility on Φ(θ), here within a neighbourhood of z̄n. Without uniqueness a constant utility would make the theorem empty.
- Stays on paper: that the Lean definitions say what the paper says.

### (d) Lean file & verification paths
- `proofs/disagreements/chiappori-ekeland-1999-incomplete-markets/IncompleteMarkets.lean` (SHA-256: `fc486c842b8202d3f22fe5a731234019763125d83db4d783524c2e1c76ecca4f`). The checking was done by AI agents and a proof assistant. No human expert has reviewed it.

### (e) Open invitation for correction
We found no published notice on 31 December 2026. The search was not exhaustive, and some pages of the 2009 survey were not visible to us. Of Momi (Journal of Economic Theory, 2009), Anh, Duoc and Duy (2023) and Djitte (2023) we saw only abstracts or references, and we did not read the journal version of Hara (Journal of Mathematical Economics, 2011). If our reading of Theorem 1 is wrong, or a correction exists, please tell us with the exact reference.

---

## Items intentionally not listed above

- **Ioannidis, de Keijzer, and Ventre (`ioannidis-weakly-switched-cycles`):** Addresses a *conjecture* in `arXiv:2109.06608v2` (Section 7, p. 30) and ICALP 2022 (`LIPIcs` 229, 76), not a proved theorem; currently on **hold** pending access to S. D. Ioannidis's 2024 thesis and the July 2026 *ACM TALG* journal version.
- **Gast, Ioannidis, Loiseau, and Roussillon (`gast-ioannidis-loiseau-roussillon-2020-gls-suboptimal`):** Register notes record an issue with Corollary 1 (and Theorem 5(ii)) of `arXiv:1309.7824v3` as printed, but the problem was ruled **outside the scope of the monograph** (no price, trade, or capital) and is not formalized in Lean.
