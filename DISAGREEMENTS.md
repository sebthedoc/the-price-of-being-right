# Disagreements with published statements

This page records cases where a result from *The Price of Being Right* (checked in Lean 4, unless explicitly marked as on paper below) contradicts a theorem or claim stated in another published paper or preprint.

For each disagreement we give giving the exact source, version, and statement checked, what our formal proof covers versus what remains on paper, and links to the verification files. No authors have been contacted. If you spot an error in our formalization, an unstated convention in the source, or a newer version or correction that resolves the disagreement, please open an issue or send a correction — we will update this page promptly.

> **Scope note:** This page lists only contradictions with **stated theorems or claims** (plus the withdrawn direction of Bayraktar and Yu, 2018). Answers to questions that authors explicitly marked as open conjectures or unresolved (for example, `medrano-vives-existence`, `rosu-2009-price-overshooting`, `banerjee-et-al-2023-redundant-information-uniqueness`, `abmf-degroot-prob-matching`, and `zhou-etal-prepayment-alpha-zero`) appear on the main results page rather than here.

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
- Lean proof & counterexample: `wave216-open-problem/night/regular-networks-coordination/Main.lean` (SHA-256: `433676a73b4f5b2948119f8bd249a2e95dc3c771b2f8e8cd191697ced7828a9c`)
- Statement check: `wave216-open-problem/night/regular-networks-coordination/STATEMENT_CHECK.md`
- Second search: `wave216-open-problem/night/regular-networks-coordination/SECOND_SEARCH.md`
- Register card: `wave216-open-problem/register/regular-networks-coordination.md`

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
- Lean proof (Tsuzuki / Champagnat–Villemonais): `wave216-open-problem/night/tsuzuki-forward-value/Main.lean` (SHA-256: `5a31ecf7e1a609f6111998bca795a1d3605c156928c0eeaa881d65ed63cc6f99`)
- Direct He & Zhang check (paper): `wave216-open-problem/night/tsuzuki-forward-value/HE_ZHANG_CHECK.md`
- Statement check (covers both `Main.lean` and `HE_ZHANG_CHECK.md`): `wave216-open-problem/night/tsuzuki-forward-value/STATEMENT_CHECK.md`
- Second search: `wave216-open-problem/night/tsuzuki-forward-value/SECOND_SEARCH.md`
- Register card: `wave216-open-problem/register/tsuzuki-forward-value-infinity-finite.md`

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
- Lean proof & counterexample: `wave216-open-problem/night/bayraktar-yu-2018-erratum-sclms-nlabp/Main.lean` (SHA-256: `7656df64d83f49a91ad989d6fa1d928439b4b39649650295e5bc3e69b881d4fc`)
- Paper proof & audits: `wave216-open-problem/night/bayraktar-yu-2018-erratum-sclms-nlabp/PROOF.md`, `STATEMENT_CHECK.md`, `ATTACK.md`
- Verification record (JSON): `wave216-open-problem/night/bayraktar-yu-2018-erratum-sclms-nlabp/verification.json`
- Register card: `wave216-open-problem/register/bayraktar-yu-2018-erratum-sclms-nlabp.md`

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
- Internal audit trail (in research repo): `wave217-theorem-audit/audits/ostrizek-2026-existence-transparent-prices/` (`AUDIT.md`, `STATEMENT_CHECK.md`, `SECOND_SEARCH.md`, `verification.json`)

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
- Internal audit trail (in research repo): `wave217-theorem-audit/audits/moallemi-robinson-zhu-2026-uniform-loss/` (`THM10_CHECK.md`, `STATEMENT_CHECK_THM10.md`, `SECOND_SEARCH_THM10.md`, `verification_thm10.json`, commit `1d809f241`)

### (e) Open invitation for correction
If a later revision of *Uniform-Loss Automated Market Making for Prediction Markets* adds a Sobolev or principal-solution boundary condition to Theorem 10, or if any convention in Assumption 3, Definition 9, or Section 3 excludes `V(p) = (p(1-p))^(1/4)`, please share the exact wording and version so we can update this entry.

---

## Items intentionally not listed above

- **Ioannidis, de Keijzer, and Ventre (`ioannidis-weakly-switched-cycles`):** Addresses a *conjecture* in `arXiv:2109.06608v2` (Section 7, p. 30) and ICALP 2022 (`LIPIcs` 229, 76), not a proved theorem; currently on **hold** pending access to S. D. Ioannidis's 2024 thesis and the July 2026 *ACM TALG* journal version.
- **Gast, Ioannidis, Loiseau, and Roussillon (`gast-ioannidis-loiseau-roussillon-2020-gls-suboptimal`):** Register notes record an issue with Corollary 1 (and Theorem 5(ii)) of `arXiv:1309.7824v3` as printed, but the problem was ruled **outside the scope of the monograph** (no price, trade, or capital) and is not formalized in Lean.
