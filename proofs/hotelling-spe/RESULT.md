# The Osborne–Pitchik location equilibrium near 0.27 exists (computer-assisted proof)

Status: written proof, computer assisted, not peer reviewed. Dated 30 December 2026; status line updated on publication. Since then the existence of the equilibrium has been formally verified in Lean 4 assuming the Dasgupta-Maskin existence theorem (see [README.md](README.md)). Lean proves existence and the location bracket only: not the form of the price strategies, the profit value or the tie rules discussed below. Sections 4 and 5 describe the state before the formalisation, and the programs and logs named there are not published here.

## 0. Theorem

**Model** (Osborne and Pitchik = OP, *Econometrica* 55 (1987) 911–922). Consumers are uniform on [0,1], travel
cost is 1 per unit distance, each buys one unit, production cost is 0. Firm 1 chooses its distance x₁ from 0,
firm 2 its distance x₂ from 1; then both choose prices; mixed price strategies are allowed.

**Theorem.** There is x* ∈ [0.269460244208, 0.269460246208] such that the two-stage game has a subgame perfect
equilibrium in which both firms locate at distance x* from their ends and then play a symmetric mixed price
equilibrium. Its price support is the union of two short intervals with an atom at the top, and each firm's
profit is E* = 0.4930675 (± 10⁻⁷).

**What this is, and is not.**
- It settles the existence statement that OP said they argued "(although are unable to prove)" (p. 912).
- **No uniqueness of price equilibria is assumed or proved.** A subgame perfect equilibrium needs one price
  equilibrium in each subgame. We choose them: an explicit one for every unilateral deviation with deviator
  position y ∈ [0.19, 0.67]; any compact-support equilibrium elsewhere (the bounds used there hold for all of
  them). With a different choice in subgames that have several equilibria, the conclusion need not follow from
  this proof.
- Not proved: OP's further belief that this is the only perfect equilibrium with pure locations; uniqueness of
  x* under our selection; uniqueness of the subgame equilibria.
- The demand rule at price ties (a price difference of exactly z) may be any split between the two one-sided
  limits (see **Ties** in §3).

## 1. The statement in the paper

p. 912, verbatim: "We present a strategy pair for which the locations are manifestly the first-stage actions of a
Nash equilibrium, and we argue (although are unable to prove) that the strategy pair is a (subgame) perfect
equilibrium. Moreover, we argue (with somewhat less conviction) that it is the unique perfect equilibrium in
which the firms use pure strategies in the first stage. In this equilibrium, firms locate (on the unit interval)
symmetrically, at the distance 0.27 from the two endpoints".
p. 919 gives 0.266 < x < 0.274. p. 914: "We are prevented from being certain that the equilibrium is perfect
because we cannot be sure that the payoffs to the approximate subgame equilibrium we found in the complement of
P ∪ T2 are close to those of exact equilibria." Read in full from the author's page
<https://www.economics.utoronto.ca/osborne/research/OsbornePitchikEct1987.pdf>.

## 2. Has anyone proved it since? (checked before the mathematics)

Nothing found that proves it.
- Semantic Scholar: all 271 citing works listed; titles, abstracts and citation sentences scanned by keyword.
  Recent ones (Springer 2026 "Hotelling's Main Street model", "Hotelling bound" 2026, Catonini 2020) still call
  0.27 numerical. Full texts of the 271 works were not read.
- OpenAlex citation list: **not obtained** (shared daily budget exhausted). Crossref keyword search: nothing.
- Web searches (proof, computer-assisted, AI, arXiv); O. Jenner, KTH thesis 2026: numerical only.
- AI collections on GitHub: synth-laboratories/econ and /rl, lefttosolve2/open-math-agents (tree listing
  truncated; code search used too), rainwangphy/aftd, google-deepmind/formal-conjectures: no attempt at this.
- No sign that a large AI effort is on it. Unpublished or private work cannot be excluded.

## 3. Proof

Notation: z = 1 − x₁ − x₂ (distance between the firms), mᵢ = 1 + xᵢ − xⱼ, so mᵢ + z = 2(1 − xⱼ),
mᵢ − z = 2xᵢ. Firm i charging p against q gets p·d, where with u = q − p: d = 1 if u > z, d = (u + mᵢ)/2 if
|u| < z, d = 0 if u < −z, and at |u| = z any split between the one-sided limits. Kᵢ(p) is the expectation
against the rival's distribution F_j; Eᵢ is firm i's equilibrium profit; aᵢ, bᵢ the ends of its support.
S_j = 1 − F_j. For every p at which no tie has positive probability,

  **(K)**  Kᵢ(p) = p · [ xᵢ S_j(p−z) + xⱼ S_j(p+z) + ½ ∫_{p−z}^{p+z} S_j ],

with S_j(p−z) read as Pr(q ≥ p−z). (The share as a function of q jumps by xᵢ at p−z, has slope ½, and jumps by
xⱼ at p+z.)

**Ties.** Dasgupta–Maskin existence needs one rule under which total revenue is upper semicontinuous: at
q = p + z the dearer firm j gets its limit share xⱼ and the cheaper one 1 − xⱼ (any other split gives less total
revenue at the tie than in a one-sided limit). Take existence in that game. In it no equilibrium has a tie of
positive probability when xⱼ > 0 (z > 0): that needs atoms at p and p + z, and the cheaper firm (p > 0 by L0)
gains about p·xⱼ times the rival's atom by undercutting slightly. When xⱼ = 0 the share is continuous there.
So such an equilibrium is also an equilibrium under every rule that splits between the one-sided limits: on-path
payoffs are unchanged, and a deviation that hits a tie earns at most the limit of nearby prices. Hence the theorem
holds for every such rule. At z = 0, (0,0) is an equilibrium under any rule.

**Strategy of the proof.** Fix the rival at x (in the bracket) and let firm 1 be at y ∈ [0,1], x₁ = y, x₂ = x.
Let E₁(y,x) be its profit in the chosen equilibrium and E*(x) = E₁(x,x). Show: (step 2) some x* has
∂E₁/∂y(x*,x*) = 0 and E₁(·,x*) is strictly concave on [0.2684, 0.2705]; (steps 3–4) E₁(y,x*) < E*(x*) for all y
outside that window. Firm 2's deviations are the mirror image. All subgames after joint deviations get any
equilibrium (existence: OP's Lemma, p. 915, from Dasgupta–Maskin 1986).

### 3.1 Facts about every equilibrium (no computation)

Equilibria are taken from the game with prices in [0,3]; these are equilibria of the unrestricted game (OP p. 915:
payoffs are nonincreasing above 3), so supports are compact. Let z > 0.

**L0.** Eᵢ > 0: at p = z/2 every share is at least min{1, (mᵢ − z/2)/2} ≥ z/4.

**L1.** |b₁ − b₂| ≤ z. If bᵢ > bⱼ + z, prices of i above bⱼ + z sell nothing but occur with positive probability,
contradicting Eᵢ > 0.

**L2 (top price).** If bⱼ ≥ bᵢ and xᵢ > 0 then bⱼ ≤ 2z/xᵢ. Suppose not. Take p in supp F_j close to bⱼ with
Kⱼ(p) = Eⱼ and p·xᵢ > 2z, and p′ = p − 2z − η. Rival prices q ≤ bᵢ ≤ bⱼ < p + z. If q < p − z, j earns 0 at p
and at least 0 at p′. Otherwise it earns at most p(1 − xᵢ) at p and p′ at p′ (it takes the whole market), and
p′ − p(1−xᵢ) = p xᵢ − 2z − η > 0. Since Eⱼ > 0, Pr(q ≥ p − z) > 0, so p′ is a strict improvement.

**L3 (domination).** bⱼ ≤ max{(bᵢ + mⱼ)/2, bᵢ − z}. Otherwise take p in supp F_j above this maximum w with
Kⱼ(p) = Eⱼ, and p′ ∈ (w, p). For every q ≤ bᵢ the payoff at p′ is at least that at p, strictly if the latter is
positive (p ↦ p(q − p + mⱼ)/2 decreases above (q + mⱼ)/2, and p′ > q − z). So Kⱼ(p′) > Eⱼ.

**L4.** If x₂ > 0, then E₁ ≤ (1 − x₂) b₁. By L1, b₂ ≤ b₁ + z. Take prices p of firm 1 with K₁(p) = E₁ tending to
(or equal to) b₁. If F₂ has no atom at b₁ + z, Pr(q ≥ p + z) → 0 (or = 0), and the share is otherwise at most
1 − x₂. Suppose F₂ has an atom β at b₂ = b₁ + z. E₂ > 0 forces an atom α of F₁ at b₁. Let τ be firm 1's share in
the tie (b₁, b₁+z), τ ∈ [1−x₂, 1]. Firm 1 undercutting b₁ slightly gains at least b₁β(1−τ) in the limit, so τ = 1.
Then firm 2 undercutting b₂ slightly gains at least b₂ α x₂ > 0. Contradiction.

### 3.2 Regions of y covered without computation (x in the bracket)

**A. y ∈ [0, 0.19].** By L3, b₁ ≤ max{(b₂+m₁)/2, b₂−z} and symmetrically. K₁(p,q) is nondecreasing in q.
- b₁ ≤ b₂: then b₂ ≤ (b₁+m₂)/2 (the other option is below b₁), so b₂ ≤ m₂. If b₁ ≤ (b₂+m₁)/2 the two
  inequalities give bᵢ ≤ γᵢ := 1 + (xᵢ − xⱼ)/3, whence E₁ ≤ max_p K₁(p,γ₂) = max{γ₂ − z, γ₁²/2}. If instead
  b₁ ≤ b₂ − z, then b₂ ≤ (b₂ − z + m₂)/2, so b₂ ≤ m₂ − z = 2x and E₁ ≤ b₁ ≤ 2x − z.
- b₁ > b₂: then b₁ ≤ (b₂+m₁)/2 ≤ (b₁+m₁)/2, so b₂ < b₁ ≤ m₁, and E₁ ≤ max_p K₁(p,m₁) = max{m₁−z, m₁²/2}
  with m₁ − z = 2y.

The bound 2x − z is in fact negative for y ≤ 0.19, so that case cannot occur. All five numbers are below E* (checked in `certify.py`, step 5; the largest is (4x + 0.38)/3 ≈ 0.4860).

**E. y ∈ [0.665, 1−x).** Here x = min(x₁,x₂), so by L2, E₁ ≤ b₁ ≤ 2z/x ≤ 0.4865 < E*.

**F. y = 1−x** (z = 0): both prices 0 is an equilibrium; E₁ = 0.

**G. y ∈ (1−x, 1]** (firm 1 jumps past firm 2; in this paragraph x₂ means the mirrored rival distance 1−x). Mirror the line: firm 1 is at distance x₁ = 1−y from the left,
the rival at distance x₂ = 1−x from the right, z = x+y−1 ∈ (0, x]. By L4, E₁ ≤ x·b₁. If b₁ ≥ b₂, L2 gives
b₁ ≤ 2z/x₂ < 1. If b₂ > b₁, L3 gives b₂ ≤ (b₁+m₂)/2, so b₁ < b₂ ≤ m₂ ≤ 2−x. Either way
E₁ ≤ x(2−x) ≤ 0.4664 < E*.

### 3.3 Explicit equilibria for y ∈ [0.19, 0.67]

**The distributions.** Indifference, differentiated in (K), gives linear ODEs.
*Double-interval form* (types T1c, T1b, T1a). For j = 1,2 (i the other) let cⱼ = bᵢ − z, dⱼ = aᵢ + z, and
- S_j = 1 below a_j;
- on [a_j, c_j]:  S′ = S/(2xᵢ) − Eᵢ/(xᵢ (t+z)²),  S(a_j) = 1;
- on [c_j, d_j]:  S = s_j := S_j(c_j);
- on [d_j, b_j]:  F′ = Eᵢ/(xⱼ (t−z)²) − F/(2xⱼ),  F(d_j) = 1 − s_j;
- S_j = 0 from b_j on (atom δ_j = S_j(b_j−)).

The solutions are elementary plus the exponential integral Ei, and ∫S, ∫F are elementary by integrating the ODE.

**Lemma D.** Suppose Eᵢ > 0, 0 < a_j ≤ c_j ≤ d_j ≤ b_j, cᵢ < bᵢ (so |b₁−b₂| < z and two atoms never tie), and
1. Kᵢ(aᵢ) = Eᵢ, Kᵢ(bᵢ) = Eᵢ (the latter is automatic if cᵢ = dᵢ and δ_j = 0, by continuity);
2. f ≥ 0: S_j(c_j) ≤ 2Eᵢ/(c_j+z)², with **equality if c_j < d_j**; F′(b_j−) > 0; δ_j ≥ 0;
3. (II) xᵢ + xⱼ s_j + z s_j > max{0, c_j − z} · ( xⱼEᵢ/(xᵢ (a_j+z)²) + (1−s_j)/2 ), where (i,j) is as above;
4. (III) (t+z)(xᵢ f_U(t) + S_j(t)/2) − xᵢ S_j(t) − ½∫_t^{b_j} S_j > 0 for t ∈ [d_j, b_j], f_U = F′ there.

Then (F₁,F₂) is a price equilibrium with profits (E₁,E₂).

*Proof.* **CDFs.** On a lower piece let Q = (t+z)²S; where Q = 2Eᵢ one has S′ = 0 and Q′ > 0, so Q crosses 2Eᵢ
only upward; Q(c_j) ≤ 2Eᵢ gives Q ≤ 2Eᵢ, i.e. S′ ≤ 0, on the piece. On an upper piece the same argument for
(t−z)²F against 2Eᵢ, using F′(b_j−) ≥ 0, gives F′ ≥ 0. Hence 0 ≤ s_j ≤ 1.
**On the support** [aᵢ,cᵢ] ∪ [dᵢ,bᵢ] of Fᵢ: for p in the first piece, S_j(p−z) = 1 (since b_j − a_j ≤ 2z, which
is cᵢ ≤ dᵢ) and p+z runs over the upper piece of F_j; the upper ODE says (d/dp)(Kᵢ/p) = −Eᵢ/p². For p in the
second piece, S_j(p+z) = 0 and p−z runs over the lower piece of F_j; the lower ODE says the same. With condition
1, Kᵢ ≡ Eᵢ on both.
**Gap (cᵢ,dᵢ).** S_j(p+z) = 0, S_j(p−z) = 1, so Kᵢ = p(C − p/2), concave. At dᵢ it equals Eᵢ, and its left
derivative there is the support derivative (0) plus p xᵢ f_j(a_j) ≥ 0. So Kᵢ ≤ Eᵢ. (An atom of F_j at b_j only
lowers Kᵢ to the right of cᵢ.)
**Below aᵢ.** S_j(p−z) = 1. If p+z < a_j, Kᵢ = p. If p+z ∈ [a_j,c_j] (so p ≤ c_j − z), differentiate (K) and use
S_j ≥ s_j, f ≤ Eᵢ/(xᵢ(a_j+z)²): condition (II) gives Kᵢ′ > 0. If p+z ∈ [c_j,d_j], Kᵢ is concave and its left
derivative at aᵢ equals p xⱼ f_j(d_j+) ≥ 0. Together with Kᵢ(aᵢ) = Eᵢ: Kᵢ ≤ Eᵢ.
**Above bᵢ.** S_j(p+z) = 0. If p−z ∈ [c_j,d_j] (nonempty only if c_j < d_j), Kᵢ is concave there and
Kᵢ′(bᵢ+) = Kᵢ′(bᵢ−) + p xᵢ f_j(c_j−) = 0 by the equality in condition 2. If p−z ∈ [d_j,b_j], condition (III) is
exactly −Kᵢ′(p) > 0. Beyond b_j + z, Kᵢ = 0; atoms only lower Kᵢ. ∎

**Lemma G.** If conditions 1 and the densities hold and cᵢ ≤ dᵢ, then δ_j ≥ 0. At p = cᵢ = b_j − z, crossing
the atom changes Kᵢ by p xⱼ δ_j: Kᵢ(cᵢ+) = Eᵢ − p xⱼ δ_j. On [cᵢ,dᵢ], Kᵢ is concave with Kᵢ(dᵢ) = Eᵢ and
Kᵢ′(dᵢ−) ≥ 0, so Kᵢ(cᵢ+) ≤ Eᵢ. ∎

**The three types** (unknowns = equations):
| type | unknowns | equations |
|---|---|---|
| T1c (both gaps) | a₁,a₂,b₁,b₂,E₁,E₂ | equality in 2 (j=1,2), Kᵢ(aᵢ)=Eᵢ, Kᵢ(bᵢ)=Eᵢ |
| T1b (b₁ = a₁+2z, so c₂=d₂) | a₁,a₂,b₂,E₁,E₂ | equality in 2 (j=1), δ₁=0, K₁(a₁)=K₁(b₁)=E₁, K₂(a₂)=E₂ |
| T1a (bᵢ = aᵢ+2z) | a₁,a₂,E₁,E₂ | δ₁=δ₂=0, Kᵢ(aᵢ)=Eᵢ |

**Type T2** (deviator far out). Unknowns b₁, c, E₂; set E₁ = b₁²/2, a₁ = E₁, d = a₁+z, b₂ = c+z.
F₁: the lower ODE (with x₂=x, E₂) on [a₁,c], then an atom s = S₁(c) at b₁. F₂: zero below d; on [d,b₂] the upper
ODE (with x, E₁, F(d)=0); atom δ₂ at b₂. Equations: s = 2E₂/b₂²; b₁ = (E[q₂] + m₁)/2; K₂(d) = E₂.

**Lemma T2.** If 0 < a₁ < c < b₁ < a₁+2z, E₂ > 0, δ₂ ≥ 0, F₂′(b₂−) > 0, and
- h := E₂ − (b₁−z)·[ x + y s + ½∫_{b₁−2z}^{b₁} S₁ ] ≥ 0,
- x + y s + z s > max{0,c−z}·y E₂/(x d²) + (b₁−z)(1−s)/2,
- (III) for firm 1 on [d,b₂] (formula of Lemma D with x₁ = y),

then it is an equilibrium with profits (E₁,E₂).
*Proof.* CDFs as before. **Firm 1:** on [a₁,c] the upper ODE gives (K₁/p)′ = −E₁/p², and K₁(a₁) = a₁ = E₁
(there all rival prices are ≥ p+z). On [c, d+z] K₁ = p(E[q₂] − p + m₁)/2 up to the drop from the atom at b₂; this
parabola has its maximum at b₁ with value b₁²/2 = E₁, and b₁ lies in (c, d+z). Above d+z, (III) gives K₁′ < 0
(at d+z the parabola is already past its maximum). Below a₁, K₁ = p < E₁.
**Firm 2:** on [d,b₂] the lower ODE and K₂(d)=E₂ give K₂ ≡ E₂. For p > b₂, K₂′(b₂+) = p x f₁(c−) = 0 and K₂ is
concave while p−z < b₁, then drops. On (b₁−z, d) K₂ is concave, equals E₂ at d, with left derivative there
p x f₁(a₁) ≥ 0. At p = b₁−z from the left K₂ = E₂ − h ≤ E₂, and the second condition makes K₂ increasing below
b₁−z. ∎

### 3.4 How the computer closes the proof (`proof/certify.py`)

Each system F(v; y, x) = 0 is solved with a **Krawczyk operator over a whole box** Y × X in Arb ball arithmetic:
K(V) ⊂ int V proves that for every (y,x) in the box there is exactly one solution in V. All strict conditions of
Lemma D / T2 and E₁ < E* are then evaluated on the enclosure. `X` is the bracket for x*.

1. **Switching between types.** The types change at three points (values at x*):
   y₀ ≈ 0.2465659 (T2 → T1c), y₁ ≈ 0.4495541 (T1c → T1b), y₂ ≈ 0.5130204 (T1b → T1a). On a small window around
   each, both systems are solved, every other condition holds strictly except those that are the switching quantity
   in another form (the atom δ₁ on the y₁ window and δ₂ on the y₂ window, which are ≥ 0 on the valid side by
   Lemma G; the length b₁−d₁ on the y₀ window, identically equal to c₂−a₂), and the one quantity that changes sign
   (left type: h, gap d₂−c₂, gap d₁−c₁; right type: length c₂−a₂, density f₂(c₂), density f₁(c₁)) is shown to be
   strictly monotone along the solution (implicit differentiation). Both vanish at the same point:
   - y₀: T1c at length c₂−a₂ = 0 has s₂ = 1, E₁ = a₁ = b₁²/2 and K₂(b₁−z) = E₂, i.e. it solves T2 with h = 0.
   - y₁: T1c at gap d₂ = c₂ has, by (K) across the atom, p y δ₁ = K₂(c₂−) − K₂(c₂+) = 0, so δ₁ = 0: it solves T1b.
   - y₂: likewise T1c-gap d₁ = c₁ forces δ₂ = 0, so T1b solves T1a.

   The code checks that the transformed solution lies inside the other type's uniqueness box. Hence for every y
   in the window at least one of the two is a valid equilibrium (left type for y ≤ yₖ, right type for y ≥ yₖ).
2. **Existence of x*, local maximum.** g(x) = ∂E₁/∂y(x,x) is +1.55·10⁻⁸ at the left end of the bracket and
   −1.55·10⁻⁸ at the right end, on one solution branch, so g(x*) = 0 for some x* inside. Over 5250 boxes
   y ∈ [0.2684,0.2705], x ∈ X: ∂²E₁/∂y² ≤ −6.5 (an enclosure bound; the value is about −11.8). The boxes are checked to lie on one branch. So y = x* maximizes
   E₁(·,x*) on the window. At y = x the solution is symmetric (uniqueness in a box invariant under swapping the
   firms), so both firms earn E*.
3. **Global.** On the rest of [0.19, 0.67] (about 3100 boxes: T2, T1c, T1b, T1a) E₁ < E* − 2·10⁻⁷ at least.
   With 3.2 this covers every y ∈ [0,1]. ∎

## 4. Verification

| what | file | result |
|---|---|---|
| certificate (Arb, 110 bit), ~75 s | `proof/certify.py` → `certificate.json`, log `certify.log` | ALL CERTIFIED |
| test from the raw payoff definition, no formulas of §3 (floating point, not rigorous) | `proof/sanity.py`, `sanity.log` | no price gains more than 10⁻⁶ (discretization; shrinks ∝ 1/N) for either firm, all four types |
| independent interval checker (mpmath iv), ~12 min | `proof/check.py`, `check.log` | ALL CHECKS PASSED |
| Lean: lemma L2 only | `proof/TopPrice.lean` | builds |

Run: `python3 certify.py certificate.json` (needs `python-flint`; `sanity.py` also `numpy`, `scipy`; `check.py` needs `mpmath`). The temporary Python environment used here has been deleted.

Trust base: the lemmas above (read by hand), Arb's correctness through python-flint, the short automatic
differentiation classes in `certify.py`, and Dasgupta–Maskin existence for the subgames where no explicit
equilibrium is given.

## 5. Independent check and Lean

- **Lean** (`proof/TopPrice.lean`, builds against Mathlib; axioms: propext, Classical.choice, Quot.sound only):
  lemma L2, the top-price bound, for arbitrary probability distributions. Nothing else is formalized; Lemmas D,
  T2, G and the numerics are not.
- **Independent check** (`proof/check.py`, `proof/check.log`, `proof/REVIEW.md`): a second AI agent with a fresh
  context (same model family as the author, so not a human or cross-model review) wrote its own mpmath interval
  checker, with its own Ei, derivatives and Krawczyk test, from the statements of §3 before reading `certify.py`,
  taking only the x bracket, box list and windows from `certificate.json`. All checks passed (731 s): coverage of
  [0.19, 0.67] without holes, E* ∈ [0.49306746483, 0.49306746621], E* − E₁ ≥ 3.9·10⁻⁶ on its boxes, E₁″ ≤ −5.24
  on the concavity window, the three switches. It read the lemmas by hand and found no fatal flaw; its five
  needs-fix and three cosmetic points are repaired in this version (N5 by an added assertion in `certify.py`,
  re-run). Its program does not check the lemmas, Dasgupta–Maskin existence, or the redundant switching
  quantities listed in §3.4, and it trusts mpmath's directed rounding.
