# Technical Report: Conjecture 5.1 (Biggar, Papadimitriou, Piliouras, arXiv:2602.16016v2)

Date: 2026-12-29
Target card: `biggar-papadimitriou-piliouras-nash-dynamics` (Wave 5, Card 1, Significance 5/5)
Primary source: Oliver Biggar, Christos Papadimitriou, and Georgios Piliouras, "On the Complexity of Learning Nash Equilibria", arXiv:2602.16016v2 [cs.GT] (v1 submitted 17 Feb 2026, v2 revised 15 Apr 2026).

## 1. Status Check (April to December 2026)

Web searches across arXiv, zenodo.org, palomar-registry.org, and GitHub found no proof, counterexample, v3 revision, or Lean formalization of Conjecture 5.1 (or Conjecture 6.1) between April 2026 and December 2026. The conjecture remains open.

Note on page numbering: the PDF has 16 pages, where PDF page 1 is an unnumbered title/abstract page. Printed page numbers are therefore one less than PDF page numbers: Conjecture 5.1 appears on printed p. 9 (PDF p. 10), and Conjecture 6.1 appears on printed p. 13 (PDF p. 14).

## 2. Verbatim Definitions and Statements from arXiv:2602.16016v2

### 2.1 Local tractability
From Section 1, printed p. 1 (PDF p. 2):
"Implicit in the requirements of a 'sensible' learning dynamic is local tractability, meaning that for any given game, the displacement \phi(x) - or the gradient \dot{\phi}(x) for a continuous-time dynamic - can be computed at any mixed strategy profile x in time that is polynomial in the description of the game."

### 2.2 Nash convergence hierarchy (Definition 2.1)
From Section 2, printed p. 4 (PDF p. 5):
- (A) Nash-convergence: "for all x \in X_G, \lim_{t \to \infty} \phi(x, t) exists and is a Nash equilibrium."
- (B) Uniform Nash convergence: "(A) with a Lyapunov function, L: X_G \to [0, 1], such that, if x is not a Nash equilibrium, L(\phi(x, t)) < L(x) for all t > 0."
- (A+)/(B+): "(A) or (B) with the addition of Nash stationarity, the requirement that all Nash equilibria are fixed points of the dynamic."
- (C) Global Nash-convergence ([MPPS23]): "(B+) with the additional requirement that, if N and N' are Nash equilibria in the same connected component of the Nash equilibrium set, then L(N) = L(N')."

### 2.3 Lyapunov Impossibility Theorem (Theorem 4.4)
From Section 4.4, printed p. 8 (PDF p. 9):
"Suppose that a pair f and L of arithmetic circuits exist where f defines a locally tractable Nash-convergent dynamic \phi(x, t) := f^t(x) for all games and L defines a locally tractable Lyapunov function for \phi. Then PPAD = CLS."

### 2.4 The Impossibility Conjecture (Conjecture 5.1 / Conjecture 6.1)
From Section 5, printed p. 9 (PDF p. 10):
"If a locally tractable Nash-convergent dynamic exists for every game, then P = PPAD."
Restated in Section 6, printed p. 13 (PDF p. 14):
"If for all games there is a locally tractable Nash-convergent dynamic, then PPAD = P."

### 2.5 The Proving Game (PG) and Theorem 5.3
From Section 5.1, printed p. 10 (PDF p. 11):
- Bob chooses a polynomial p; a two-player game G is chosen.
- For p(|G|) rounds, Bob computes a query point x \in X_G in time p(|G|), and Alice replies with \phi(x).
- Alice prevails on G if Bob fails to output an r(|G|)^{-1}-approximate Nash equilibrium of G (where r is the polynomial from [CD06] for which finding an r(|G|)^{-1}-approximate Nash equilibrium is PPAD-complete) and Alice exhibits a legitimate Nash-convergent dynamic \Phi on G consistent with all replies. Otherwise Bob prevails.
- Theorem 5.3: "If P \neq PPAD, PG is a forced win by Alice."

## 3. Verified Technical Gaps and Errata in arXiv:2602.16016v2

Before stating our new partial theorem, we record two substantive gaps (both fixable) and several minor slips found by inspecting the proofs line by line.

### 3.1 Gaps in Theorem 4.4 (printed pp. 8-9, PDF pp. 9-10)
1. Unstated Nash-stationarity hypothesis: the proof writes "If y_2 is a Nash equilibrium, then f(y_2) = y_2 and so C(y) = y." This requires type (B+), not merely type (B).
2. Excessively strong discreteness hypotheses: Section 4.4 requires f to map \pi(|G|)-bit rational profiles to \pi(|G|)-bit rational profiles, L to take exact integer values in [2^{\pi(|G|)}], and every orbit to terminate at an exact Nash equilibrium in finitely many steps. None of these is implied by Definition 2.1(B).
3. Monotonicity reversal and notation typo: Definition 2.1(B) defines L as strictly decreasing, whereas Section 4.4 writes L(f(x)) > L(x) (trivially equivalent up to sign). The proof also writes C: [2^{2\pi(|G|)+1}] \to [2^{2\pi(|G|)+1}] with a missing parenthesis on printed p. 9.

All of gaps (1)-(3) are completely removed in Theorem A below.

### 3.2 Gaps in Theorem 5.3 (Proving Game, printed pp. 10-12, PDF pp. 11-13)
1. Triangle-inequality slip (printed p. 12, PDF p. 13): assuming a 2\gamma^2-approximate cycle (\|\Phi(x_i) - x_{i+1}\| \le 2\gamma^2) and having proved \|x_j - q_j\| \le \gamma^3 \mathrm{poly}(|G|), the proof asserts that "x_{i+1} lies within \epsilon^3 \mathrm{poly}(|G|) of q_{i+1}" (meaning \gamma^3 \mathrm{poly}(|G|)) and bounds the distance from T to the line through \phi(q_i) and q_{i+1} by 2\gamma^3 \mathrm{poly}(|G|) / (\gamma \mathrm{poly}(|G|)) = \gamma^2 \mathrm{poly}(|G|). In fact, one only has
   \|\Phi(x_i) - q_{i+1}\| \le \|\Phi(x_i) - x_{i+1}\| + \|x_{i+1} - q_{i+1}\| \le 2\gamma^2 + \gamma^3 \mathrm{poly}(|G|),
   which yields a distance bound of O(\gamma \cdot \mathrm{poly}(|G|)), not \gamma^2 \mathrm{poly}(|G|).
   Fix: either (a) set \gamma = 2^{-3|G|} (still representable in polynomial bits, so Bob can still compute \phi(q) = q + \gamma\beta(q) in polynomial time), which makes O(\gamma \cdot \mathrm{poly}(|G|)) \le 2^{-2|G|} for large |G|; or (b) apply compactness to obtain a \delta-approximate cycle with \delta = \gamma^4, which restores the O(\gamma^3 \mathrm{poly}(|G|)) numerator.
2. Exact simplification of \Phi inside B_q: inside B_q (radius \gamma^2 around q), \epsilon_i = \|x - q\| / \gamma^2 and x' is the radial projection of x from q onto \partial B_q, so \epsilon_i (x' - q) = x - q. Substituting into the paper's formula gives
   \Phi(x) = x + \epsilon_i(T - x') + (1 - \epsilon_i)\gamma\beta(q) = \epsilon_i T + (1 - \epsilon_i)(q + \gamma\beta(q)) = \epsilon_i T + (1 - \epsilon_i)\phi(q).
   This identity makes both invariance (\Phi(x) \in X_G by convexity of X_G) and continuity at x = q immediate.
3. Minor slips: printed p. 10 cites "Lemma 5.1" instead of Lemma 5.2; printed p. 11 Lemma 5.4 writes "between x and y" instead of "between y and z"; printed p. 12 repeatedly writes "poly(|G|)" where "1/poly(|G|)" is intended for lower bounds (\|T - x'_i\| \ge 1/\mathrm{poly}(|G|), |\beta(x_i)_k| \ge 1/\mathrm{poly}(|G|), \epsilon_j \ge \gamma / \mathrm{poly}(|G|)).

## 4. New Partial Results Beyond arXiv:2602.16016v2

### 4.1 Theorem A (Robust Lyapunov Impossibility Theorem)

For a two-player game G with utilities in [0, 1] and size m = |G|, define the polynomial-time computable Nash regret
  reg_G(x) = max_{i \in {1,2}} max_{a \in S_i} (u_i(a, x_{-i}) - u_i(x)).
By [CD06], there is a fixed polynomial r such that computing an x \in X_G with reg_G(x) \le \varepsilon := 1/r(m) is PPAD-complete.

Theorem A. Suppose there exist polynomial-time computable functions f_G: X_G \to X_G and L_G: X_G \to [0, 1] (approximable in polynomial time to any inverse-exponential additive accuracy) and polynomials p, q such that for every two-player game G of size m:
1. (Quantitative descent off \varepsilon-Nash) For every x \in X_G with reg_G(x) > \varepsilon = 1/r(m),
   L_G(f_G(x)) \le L_G(x) - 2^{-p(m)}.
2. (Lipschitzness of L_G) For all x, y \in X_G,
   |L_G(x) - L_G(y)| \le 2^{q(m)} \|x - y\|_\infty.

We do NOT require continuity of f_G, Nash stationarity (f_G(x^*) = x^*), convergence to exact Nash equilibria, finite-step termination, or closure of f_G on a finite-precision grid. Then PPAD \subseteq PLS, and hence PPAD = CLS.

Proof. Fix a two-player game G of size m = |G|. Set s(m) = p(m) + q(m) + 2, M = 2^{s(m)}, and \delta = 1/M = 2^{-s(m)}. Define the rational simplex grid
  X_{G,\delta} = { x \in X_G : for each i, a, x_{i,a} = k_{i,a}/M with k_{i,a} \in Z_{\ge 0} and \sum_{a \in S_i} k_{i,a} = M }.
Define a polynomial-time rounding map R_\delta: X_G \to X_{G,\delta} as follows: for each player i, set k'_{i,a} = \lfloor M x_{i,a} \rfloor and d_i = M - \sum_{a \in S_i} k'_{i,a}. Since M x_{i,a} - k'_{i,a} \in [0, 1) and sums to the integer d_i, we have 0 \le d_i < |S_i|. Increment k'_{i,a} by 1 for the first d_i strategies a \in S_i to obtain k_{i,a}, and set R_\delta(x)_{i,a} = k_{i,a}/M. Then R_\delta(x) \in X_{G,\delta} and |R_\delta(x)_{i,a} - x_{i,a}| \le 1/M = \delta for every i, a.

Let g(x) = R_\delta(f_G(x)) \in X_{G,\delta}. By Lipschitzness of L_G,
  |L_G(g(x)) - L_G(f_G(x))| \le 2^{q(m)} \delta = 2^{-p(m)-2}.
Hence for every x \in X_{G,\delta} with reg_G(x) > \varepsilon,
  L_G(g(x)) \le L_G(x) - 2^{-p(m)} + 2^{-p(m)-2} = L_G(x) - (3/4) 2^{-p(m)}.

Let \tilde{L}_G(x) be a polynomial-time rational approximation satisfying |\tilde{L}_G(x) - L_G(x)| \le 2^{-p(m)-4}. Set K = 2^{p(m)+3} and define the integer potential
  V(x) = \lfloor K (1 - \tilde{L}_G(x)) \rfloor \in {0, 1, ..., K + 1}
(clamping \tilde{L}_G to [0, 1] keeps V(x) \in {0, ..., K}). For every x \in X_{G,\delta} with reg_G(x) > \varepsilon,
  K(\tilde{L}_G(x) - \tilde{L}_G(g(x))) \ge K((3/4) 2^{-p(m)} - 2 \cdot 2^{-p(m)-4}) = K (5/8) 2^{-p(m)} = 5,
and therefore
  V(g(x)) \ge K(1 - \tilde{L}_G(g(x))) - 1 \ge K(1 - \tilde{L}_G(x)) + 4 \ge V(x) + 4 > V(x).

Each x \in X_{G,\delta} is encoded as a tuple of non-negative integers k_{i,a} \in {0, ..., M}, taking B = (|S_1| + |S_2|)(s(m) + 1) = poly(m) bits; denote this encoding by enc(x) \in {0, ..., 2^B - 1}. Let N = \lceil \log_2(K + 2) \rceil + B + 1 = poly(m). Pick an arbitrary grid profile x_0 \in X_{G,\delta} (for example, a pure strategy profile). If reg_G(x_0) \le \varepsilon, output x_0 immediately. Otherwise, define an ITER circuit C: {0, ..., 2^N - 1} \to {0, ..., 2^N - 1} on integers z = v \cdot 2^B + w (with 0 \le w < 2^B) as follows:
- If z = 0: set C(0) = (V(x_0) + 1) \cdot 2^B + enc(x_0).
- If w = enc(x) for some x \in X_{G,\delta} and v = V(x) + 1:
  - if reg_G(x) \le \varepsilon, set C(z) = z;
  - if reg_G(x) > \varepsilon, set C(z) = (V(g(x)) + 1) \cdot 2^B + enc(g(x)).
- Otherwise: set C(z) = z.

Clearly C is computable in time poly(m), C(0) > 0, and C(z) \ge z for all z (in the non-\varepsilon-Nash case, V(g(x)) + 1 \ge V(x) + 2, so C(z) \ge (v + 1)2^B > v 2^B + w = z).

Let y be any solution to this ITER instance, so C(y) > y and C(C(y)) = C(y). Since C(y) > y, either y = 0 or y = (V(x) + 1)2^B + enc(x) for some x \in X_{G,\delta} with reg_G(x) > \varepsilon. In the first case C(y) encodes x_0 with reg_G(x_0) > \varepsilon, which implies C(C(y)) > C(y), a contradiction. Thus y encodes x \in X_{G,\delta} with reg_G(x) > \varepsilon, and C(y) = (V(x') + 1)2^B + enc(x') where x' = g(x) \in X_{G,\delta}. Because C(C(y)) = C(y), we must have reg_G(x') \le \varepsilon. Therefore x' is an \varepsilon-approximate Nash equilibrium of G.

This gives a polynomial-time many-one reduction from \varepsilon-Nash to ITER, proving PPAD \subseteq PLS. By [FGHS21], CLS = PPAD \cap PLS, so PPAD = CLS. QED.

### 4.2 Corollary A1 (Continuous-Time Flow Version)

Suppose v_G is a Lipschitz vector field on X_G with associated flow \phi_G(x, t) \in X_G (approximable to any inverse-exponential additive accuracy in polynomial time for step size t = 2^{-t_0(m)}), and L_G: X_G \to [0, 1] is a C^1 Lyapunov function (approximable in polynomial time to any inverse-exponential additive accuracy, as in Theorem A) satisfying:
- \|v_G(x)\|_2 \le 2^{a_0(m)}, \|v_G(x) - v_G(y)\|_2 \le 2^{a_1(m)} \|x - y\|_2,
- \|\nabla L_G(x)\|_2 \le 2^{b_0(m)}, \|\nabla L_G(x) - \nabla L_G(y)\|_2 \le 2^{b_1(m)} \|x - y\|_2,
- \nabla L_G(x) \cdot v_G(x) \le -2^{-p(m)} whenever reg_G(x) > \varepsilon = 1/r(m).

Then PPAD = CLS.

Proof. Pick a polynomial t_0(m) and set \eta = 2^{-t_0(m)} so that
  \eta \cdot 2^{a_0(m)} (2^{b_1(m) + a_0(m)} + 2^{b_0(m) + a_1(m)}) \le (1/2) 2^{-p(m)}.
For every t \in [0, \eta], \|\phi_G(x, t) - x\|_2 \le \eta 2^{a_0(m)}, so
  \nabla L_G(\phi_G(x, t)) \cdot v_G(\phi_G(x, t)) \le \nabla L_G(x) \cdot v_G(x) + (1/2) 2^{-p(m)} \le -(1/2) 2^{-p(m)}.
Integrating over t \in [0, \eta] gives
  L_G(\phi_G(x, \eta)) \le L_G(x) - (\eta/2) 2^{-p(m)} = L_G(x) - 2^{-p(m) - t_0(m) - 1}.

Note that \|\nabla L_G(x)\|_2 \le 2^{b_0(m)} implies L_G is 2^{b_0(m)}-Lipschitz in \|\cdot\|_2 and 2^{b_0(m)}\sqrt{|S_1| + |S_2|}-Lipschitz in \|\cdot\|_\infty. Compute a polynomial-time approximation \tilde{f}_G(x) to \phi_G(x, \eta) with additive error
  \|\tilde{f}_G(x) - \phi_G(x, \eta)\|_\infty \le 2^{-p(m) - t_0(m) - b_0(m) - 3} / \sqrt{|S_1| + |S_2|},
so that \|\tilde{f}_G(x) - \phi_G(x, \eta)\|_2 \le 2^{-p(m) - t_0(m) - b_0(m) - 3}. Define f_G(x) = \Pi_{X_G}(\tilde{f}_G(x)), where \Pi_{X_G} is the polynomial-time Euclidean projection onto the closed convex set X_G = \Delta_{|S_1|} \times \Delta_{|S_2|}. Since \phi_G(x, \eta) \in X_G and Euclidean projection onto a closed convex set is non-expansive,
  \|f_G(x) - \phi_G(x, \eta)\|_2 \le \|\tilde{f}_G(x) - \phi_G(x, \eta)\|_2 \le 2^{-p(m) - t_0(m) - b_0(m) - 3}.
By 2^{b_0(m)}-Lipschitzness of L_G in \|\cdot\|_2,
  |L_G(f_G(x)) - L_G(\phi_G(x, \eta))| \le 2^{-p(m) - t_0(m) - 3} = (1/4) 2^{-p(m) - t_0(m) - 1}.
Consequently, whenever reg_G(x) > \varepsilon,
  L_G(f_G(x)) \le L_G(x) - (3/4) 2^{-p(m) - t_0(m) - 1} \le L_G(x) - 2^{-p(m) - t_0(m) - 2}.
Applying Theorem A to f_G: X_G \to X_G and L_G with p'(m) = p(m) + t_0(m) + 2 and q'(m) = b_0(m) + \lceil (1/2)\log_2(|S_1| + |S_2|) \rceil yields PPAD = CLS. QED.

### 4.3 Remark on the Proving Game and Uniformity / Stationarity

For non-overlapping balls B_q, the simplification \Phi(x) = \epsilon_i T + (1 - \epsilon_i)\phi(q) from Section 3.2 holds verbatim. Together with the fix \gamma = 2^{-3|G|} (or \delta = \gamma^4 in the approximate-cycle argument), Alice's winning dynamic \Phi in Theorem 5.3 has {T} as its unique chain-recurrent component on G. By Conley's Fundamental Theorem of Dynamical Systems, \Phi is uniformly Nash-convergent (type B), not merely type (A). We do not claim type (B+), as Nash stationarity is not enforced at other equilibria T' \ne T. Note also that the paper handles overlapping balls B_q by merging them into larger spheres S_i and setting \Phi(x) = x + \gamma\beta(x) inside S_i (printed p. 11, PDF p. 12), but leaves that overlapping-ball case unproved ("for the sake of simplicity we shall proceed assuming that the balls B_q do not overlap"). Thus, in the non-overlapping regime, the black-box barrier of Theorem 5.3 already applies to locally tractable uniformly Nash-convergent dynamics of type (B) without a locally tractable Lyapunov oracle.

## 5. Assessment and Next-Step Recommendations

1. Conjecture 5.1 itself remains wide open: Theorem 5.3 (even after fixing the triangle-inequality slip and upgrading \Phi to type B) rules out pure black-box reductions to PPAD, and Theorem A still requires a locally tractable Lyapunov function L_G to obtain PPAD = CLS.
2. Highest-leverage follow-up attacks on arXiv:2602.16016v2:
   - Non-black-box white-box reduction without L_G: investigate whether a circuit f_G defining a locally tractable Nash-convergent dynamic can be compiled (via Brouwer/PPAD or circuit-SAT/Turing-machine topology) into an End-of-Line or CLS instance without an explicit Lyapunov circuit L_G.
   - Lyapunov-augmented Proving Game: formally determine whether Alice still forces a win when Bob can query both \phi(x) and a Lyapunov function L(x) in a black-box manner (intuitively yes via query lower bounds for PLS, but making the online consistency of L(q_t) with the Nash-equilibrium-free interactive phase completely rigorous is a clean standalone theorem).
   - Lean 4 formalization: Theorem A (the discrete rounding + ITER reduction) is short, completely elementary, and well-suited for formalization in Lean 4 on top of Mathlib if the project wants a verified complexity-reduction artifact.
   - Strengthening Theorem 4.3 (Type 2) from NP = RP to NP = P, as suggested by the authors at the end of Section 4.3 (printed p. 8).
