import Mathlib

/-!
Rochet and Tirole, "Platform Competition in Two-Sided Markets", JEEA 1(4) (2003), 990-1029.
Model details and page numbers "WP p." are those of the authors' working paper of 13 December 2002.
"JEEA p." are the typeset pages.

The captive-buyer half of Proposition 5(2) does not hold as stated: under competition between associations and
the paper's regularity condition, the sign of dpB/dθ is the sign of 2σ - 1.
-/

set_option autoImplicit false
noncomputable section

namespace RT5

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ## The paper's definitions -/

/- WP p.13: "DiB = Pr(bBi - pBi > 0), (8) and dBi(pB1, pB2) = Pr[bBi - pBi > max(0, bBj - pBj)]. (9)"
`ν` is the distribution of the buyer's pair of gross surpluses (b1, b2). WP p.14: "We assume that
the distribution of (bB1, bB2) is symmetric" (`Symm`), hence "DB1(pB) = DB2(pB) = Dhat^B(pB)" and
"dB1(pB1, pB2) = dB2(pB2, pB1)". So `dB ν own other` serves both platforms. -/
def Dhat (ν : Measure (ℝ × ℝ)) (p : ℝ) : ℝ := ν.real {b | p < b.1}

def dB (ν : Measure (ℝ × ℝ)) (own other : ℝ) : ℝ :=
  ν.real {b | max 0 (b.2 - other) < b.1 - own}

def Symm (ν : Measure (ℝ × ℝ)) : Prop := ν.map Prod.swap = ν

/- WP p.16: "the sellers' quasi-demand function: DS(pS) = Pr(bS > pS)". `μ` is the distribution
of the seller's gross surplus bS. -/
def DS (μ : Measure ℝ) (p : ℝ) : ℝ := μ.real (Ioi p)

/-! ### The sellers' choice and the volume of an association

WP p.15: "Suppose that platform 1 is cheaper for sellers ... A seller of type bS has three
possibilities: no trade, affiliation with platform 1 only, affiliation with both platforms. ...
The corresponding expected net surpluses of a seller of type bS are respectively (bS - pS1) DB1(pB1)
and (bS - pS1) dB1(pB1, pB2) + (bS - pS2) dB2(pB1, pB2)." WP p.13: "whenever a seller is
affiliated with the two platforms, the buyer chooses the one on which the transaction takes place."
Affiliation with platform 2 only is also allowed here (the paper notes it is dominated). -/
inductive Choice | none | one | two | both
  deriving DecidableEq

instance : Fintype Choice :=
  ⟨{.none, .one, .two, .both}, fun c => by cases c <;> simp⟩

/- s1, s2: seller prices. D1, D2: one-platform demands. d1, d2: demands for each platform when the
seller is on both. All demands include the captive buyers. -/
structure Market where
  s1 : ℝ
  s2 : ℝ
  D1 : ℝ
  D2 : ℝ
  d1 : ℝ
  d2 : ℝ

def surplus (M : Market) (b : ℝ) : Choice → ℝ
  | .none => 0
  | .one => (b - M.s1) * M.D1
  | .two => (b - M.s2) * M.D2
  | .both => (b - M.s1) * M.d1 + (b - M.s2) * M.d2

/- Transactions on platform 1 per unit of seller mass, WP p.16, formula (13). -/
def trans1 (M : Market) : Choice → ℝ
  | .none => 0
  | .one => M.D1
  | .two => 0
  | .both => M.d1

def Optimal (M : Market) (b : ℝ) (c : Choice) : Prop := ∀ c', surplus M b c' ≤ surplus M b c

open Classical in
/- The largest and the smallest number of transactions on platform 1 that an optimal choice of the
seller of type b allows. They differ only when the seller is indifferent. -/
def hi (M : Market) (b : ℝ) : ℝ :=
  Finset.univ.sup' ⟨Choice.none, Finset.mem_univ _⟩
    fun c => if Optimal M b c then trans1 M c else 0

open Classical in
def lo (M : Market) (b : ℝ) : ℝ :=
  Finset.univ.inf' ⟨Choice.none, Finset.mem_univ _⟩
    fun c => if Optimal M b c then trans1 M c else hi M b

/- WP p.16: volume Q1, under the most and the least favourable tie breaking. -/
def Vhi (μ : Measure ℝ) (M : Market) : ℝ := ∫ b, hi M b ∂μ

def Vlo (μ : Measure ℝ) (M : Market) : ℝ := ∫ b, lo M b ∂μ

/- The market seen by platform 1 when it charges (pB1, pS1), the rival charges (pB2, pS2) and each
platform has captive mass θ. WP p.23: "dBi(pB1, pB2, θ) = dBi(pB1, pB2) + θ,
DB(pB, θ) = DB(pB) + θ, Dhat^B(pB, θ) = Dhat^B(pB) + θ." -/
def market (ν : Measure (ℝ × ℝ)) (θ pB1 pS1 pB2 pS2 : ℝ) : Market where
  s1 := pS1
  s2 := pS2
  D1 := Dhat ν pB1 + θ
  D2 := Dhat ν pB2 + θ
  d1 := dB ν pB1 pB2 + θ
  d2 := dB ν pB2 pB1 + θ

/- WP p.21: "pBi + pSi = c + m, (19)" and "The outcome of the competition between the two
associations is characterized by two price vectors (pBi, pSi), i = 1, 2, such that: for all i,
(pBi, pSi) maximizes the volume Qi on system i subject to (19), taking as given the price vector
(pBj, pSj) on the other system." Symmetric equilibrium at buyer price q, total price P = c + m. No
deviation, under any tie breaking, beats the volume at q under the least favourable tie breaking. -/
def Equilibrium (ν : Measure (ℝ × ℝ)) (μ : Measure ℝ) (P θ q : ℝ) : Prop :=
  ∀ r : ℝ, Vhi μ (market ν θ r (P - r) q (P - q)) ≤ Vlo μ (market ν θ q (P - q) q (P - q))

/-! ### The equilibrium condition, WP p.43 (JEEA p.1022)

"λB0(pB, θ) σ(pB, θ) - λS(c + m - pB, θ) = 0, where λB0 = -(∂dB1/∂pB1)/dB1 (pB, pB, θ) ... and
σ(pB, θ) = 2 - Dhat^B(pB, θ)/dB(pB, θ)", and "λS = -(DS)'/DS". The functions below are written for
arbitrary quasi-demands `d` (own price, other price), `Dh` and `D`. -/
def lam0 (d : ℝ → ℝ → ℝ) (p θ : ℝ) : ℝ := -(deriv (fun r => d r p + θ) p) / (d p p + θ)

def sig (d : ℝ → ℝ → ℝ) (Dh : ℝ → ℝ) (p θ : ℝ) : ℝ := 2 - (Dh p + θ) / (d p p + θ)

def lamS (D : ℝ → ℝ) (s : ℝ) : ℝ := -(deriv D s) / D s

def psi (d : ℝ → ℝ → ℝ) (Dh D : ℝ → ℝ) (P p θ : ℝ) : ℝ :=
  lam0 d p θ * sig d Dh p θ - lamS D (P - p)

/-! ## Theorem 1: the sign, for general differentiable quasi-demands -/

/-- dψ/dθ = (λ0/(d + θ)) (1 - 2σ). -/
theorem hasDerivAt_psi_theta (d : ℝ → ℝ → ℝ) (Dh D : ℝ → ℝ) (P p θ : ℝ) (h : d p p + θ ≠ 0) :
    HasDerivAt (fun t => psi d Dh D P p t)
      (lam0 d p θ / (d p p + θ) * (1 - 2 * sig d Dh p θ)) θ := by
  have hd : ∀ t, deriv (fun r => d r p + t) p = deriv (fun r => d r p) p := fun t =>
    deriv_add_const t
  have h1 : HasDerivAt (fun t => d p p + t) 1 θ := (hasDerivAt_id θ).const_add _
  have h2 : HasDerivAt (fun t => Dh p + t) 1 θ := (hasDerivAt_id θ).const_add _
  unfold psi lam0 sig
  simp only [hd]
  have h3 := ((hasDerivAt_const θ (-(deriv (fun r => d r p) p))).div h1 h).mul
    ((h2.div h1 h).const_sub 2)
  refine (h3.sub_const (lamS D (P - p))).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- If ψ is differentiable in (p, θ), dψ/dp > 0 (the regularity condition) and `q θ` is a
differentiable solution of ψ(q θ, θ) = 0, then dq/dθ = (λ0/(d+θ)) (2σ - 1) / (dψ/dp). -/
theorem deriv_price (d : ℝ → ℝ → ℝ) (Dh D : ℝ → ℝ) (P θ₀ q' ψp : ℝ) (q : ℝ → ℝ)
    (hd0 : d (q θ₀) (q θ₀) + θ₀ ≠ 0)
    (hψ : DifferentiableAt ℝ (fun x : ℝ × ℝ => psi d Dh D P x.1 x.2) (q θ₀, θ₀))
    (hp : HasDerivAt (fun p => psi d Dh D P p θ₀) ψp (q θ₀)) (hreg : 0 < ψp)
    (hq : HasDerivAt q q' θ₀) (hsol : ∀ᶠ θ in 𝓝 θ₀, psi d Dh D P (q θ) θ = 0) :
    q' = lam0 d (q θ₀) θ₀ / (d (q θ₀) (q θ₀) + θ₀) * (2 * sig d Dh (q θ₀) θ₀ - 1) / ψp := by
  set F : ℝ × ℝ → ℝ := fun x => psi d Dh D P x.1 x.2 with hF
  set L := fderiv ℝ F (q θ₀, θ₀) with hL
  have hFd : HasFDerivAt F L (q θ₀, θ₀) := hψ.hasFDerivAt
  have e1 : HasDerivAt (fun p => psi d Dh D P p θ₀) (L (1, 0)) (q θ₀) :=
    hFd.comp_hasDerivAt (q θ₀)
      (f := fun p : ℝ => (p, θ₀)) ((hasDerivAt_id (q θ₀)).prodMk (hasDerivAt_const (q θ₀) θ₀))
  have e2 : HasDerivAt (fun t => psi d Dh D P (q θ₀) t) (L (0, 1)) θ₀ :=
    hFd.comp_hasDerivAt θ₀
      (f := fun t : ℝ => (q θ₀, t)) ((hasDerivAt_const θ₀ (q θ₀)).prodMk (hasDerivAt_id θ₀))
  have e3 : HasDerivAt (fun t => psi d Dh D P (q t) t) (L (q', 1)) θ₀ :=
    hFd.comp_hasDerivAt θ₀
      (f := fun t : ℝ => (q t, t)) (hq.prodMk (hasDerivAt_id θ₀))
  have e4 : HasDerivAt (fun t => psi d Dh D P (q t) t) 0 θ₀ :=
    (hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq hsol
  have h0 : L (q', 1) = 0 := e3.unique e4
  have hsplit : L (q', 1) = q' * L (1, 0) + L (0, 1) := by
    have : ((q', 1) : ℝ × ℝ) = q' • (1, 0) + (0, 1) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have h1 : L (1, 0) = ψp := e1.unique hp
  have h2 := e2.unique (hasDerivAt_psi_theta d Dh D P (q θ₀) θ₀ hd0)
  rw [hsplit, h1, h2] at h0
  rw [eq_div_iff hreg.ne']
  linear_combination h0

/-- Theorem 1. With downward sloping demand, dq/dθ has the sign of 2σ - 1. -/
theorem sign_price (d : ℝ → ℝ → ℝ) (Dh D : ℝ → ℝ) (P θ₀ q' ψp : ℝ) (q : ℝ → ℝ)
    (hd0 : 0 < d (q θ₀) (q θ₀) + θ₀)
    (hslope : deriv (fun r => d r (q θ₀)) (q θ₀) < 0)
    (hψ : DifferentiableAt ℝ (fun x : ℝ × ℝ => psi d Dh D P x.1 x.2) (q θ₀, θ₀))
    (hp : HasDerivAt (fun p => psi d Dh D P p θ₀) ψp (q θ₀)) (hreg : 0 < ψp)
    (hq : HasDerivAt q q' θ₀) (hsol : ∀ᶠ θ in 𝓝 θ₀, psi d Dh D P (q θ) θ = 0) :
    (0 < q' ↔ 1 / 2 < sig d Dh (q θ₀) θ₀) ∧ (q' < 0 ↔ sig d Dh (q θ₀) θ₀ < 1 / 2) ∧
      (q' = 0 ↔ sig d Dh (q θ₀) θ₀ = 1 / 2) := by
  have h := deriv_price d Dh D P θ₀ q' ψp q hd0.ne' hψ hp hreg hq hsol
  have hl : 0 < lam0 d (q θ₀) θ₀ := by
    unfold lam0
    rw [deriv_add_const]
    exact div_pos (neg_pos.2 hslope) hd0
  set k := lam0 d (q θ₀) θ₀ / (d (q θ₀) (q θ₀) + θ₀) / ψp with hk
  have hk0 : 0 < k := div_pos (div_pos hl hd0) hreg
  have h' : q' = k * (2 * sig d Dh (q θ₀) θ₀ - 1) := by rw [h, hk]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h', mul_pos_iff_of_pos_left hk0]; constructor <;> intro <;> linarith
  · rw [h', ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hk0]
    constructor <;> intro <;> linarith
  · rw [h', mul_eq_zero, or_iff_right hk0.ne']; constructor <;> intro <;> linarith

/-- Theorem 5. When most buyers are unique (σ > 1/2) the printed direction holds. -/
theorem printed_direction (d : ℝ → ℝ → ℝ) (Dh D : ℝ → ℝ) (P θ₀ q' ψp : ℝ) (q : ℝ → ℝ)
    (hd0 : 0 < d (q θ₀) (q θ₀) + θ₀)
    (hslope : deriv (fun r => d r (q θ₀)) (q θ₀) < 0)
    (hψ : DifferentiableAt ℝ (fun x : ℝ × ℝ => psi d Dh D P x.1 x.2) (q θ₀, θ₀))
    (hp : HasDerivAt (fun p => psi d Dh D P p θ₀) ψp (q θ₀)) (hreg : 0 < ψp)
    (hq : HasDerivAt q q' θ₀) (hsol : ∀ᶠ θ in 𝓝 θ₀, psi d Dh D P (q θ) θ = 0)
    (hσ : 1 / 2 < sig d Dh (q θ₀) θ₀) :
    0 < q' ∧ deriv (fun t => P - q t) θ₀ < 0 := by
  have h := (sign_price d Dh D P θ₀ q' ψp q hd0 hslope hψ hp hreg hq hsol).1.2 hσ
  exact ⟨h, by rw [(hq.const_sub P).deriv]; linarith⟩

/-! ## General facts on the sellers' problem -/

lemma trans1_nonneg (M : Market) (h1 : 0 ≤ M.D1) (h2 : 0 ≤ M.d1) (c : Choice) :
    0 ≤ trans1 M c := by
  cases c <;> simp [trans1, h1, h2]

lemma hi_nonneg (M : Market) (b : ℝ) : 0 ≤ hi M b := by
  unfold hi
  refine Finset.le_sup'_of_le _ (Finset.mem_univ Choice.none) ?_
  simp [trans1]

lemma hi_le (M : Market) (b v : ℝ) (hv : 0 ≤ v)
    (h : ∀ c, Optimal M b c → trans1 M c ≤ v) : hi M b ≤ v := by
  unfold hi
  refine Finset.sup'_le _ _ fun c _ => ?_
  split_ifs with hc
  exacts [h c hc, hv]

/- When one choice is strictly best, both tie-breaking rules give its number of transactions. -/
lemma hi_lo_of_strict (M : Market) (b : ℝ) (c : Choice)
    (h : ∀ c', c' ≠ c → surplus M b c' < surplus M b c) (h0 : 0 ≤ trans1 M c) :
    hi M b = trans1 M c ∧ lo M b = trans1 M c := by
  have hopt : Optimal M b c := fun c' => by
    by_cases hc : c' = c
    · rw [hc]
    · exact (h c' hc).le
  have huniq : ∀ c', Optimal M b c' → c' = c := fun c' hc' => by
    by_contra hne
    exact absurd (hc' c) (not_le.2 (h c' hne))
  have hhi : hi M b = trans1 M c := by
    refine le_antisymm (hi_le M b _ h0 fun c' hc' => by rw [huniq c' hc']) ?_
    unfold hi
    exact Finset.le_sup'_of_le _ (Finset.mem_univ c) (by rw [ite_eq_left hopt])
  refine ⟨hhi, le_antisymm ?_ ?_⟩
  · unfold lo
    exact Finset.inf'_le_of_le _ (Finset.mem_univ c) (by rw [ite_eq_left hopt])
  · unfold lo
    refine Finset.le_inf' _ _ fun c' _ => ?_
    split_ifs with hc'
    · rw [huniq c' hc']
    · rw [hhi]

lemma measurable_surplus (M : Market) (c : Choice) : Measurable fun b => surplus M b c := by
  cases c <;> simp only [surplus] <;> fun_prop

lemma measurableSet_optimal (M : Market) (c : Choice) : MeasurableSet {b | Optimal M b c} := by
  unfold Optimal
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun c' =>
    measurableSet_le (measurable_surplus M c') (measurable_surplus M c)

/- `Vhi` is a genuine integral, not Mathlib's default value for non-integrable functions. -/
lemma integrable_hi (μ : Measure ℝ) [IsFiniteMeasure μ] (M : Market) : Integrable (hi M) μ := by
  classical
  have hm : Measurable (hi M) := by
    have h := Finset.measurable_sup' (s := (Finset.univ : Finset Choice))
      (f := fun (c : Choice) (b : ℝ) => if Optimal M b c then trans1 M c else 0)
      ⟨Choice.none, Finset.mem_univ _⟩ fun c _ =>
        Measurable.ite (measurableSet_optimal M c) measurable_const measurable_const
    convert h using 1
    funext b
    exact (Finset.sup'_apply _ _ _).symm
  refine Integrable.of_bound hm.aestronglyMeasurable (|M.D1| + |M.d1|) (ae_of_all _ fun b => ?_)
  rw [Real.norm_of_nonneg (hi_nonneg M b)]
  refine hi_le M b _ (by positivity) fun c _ => ?_
  cases c <;> simp only [trans1]
  · positivity
  · linarith [le_abs_self M.D1, abs_nonneg M.d1]
  · positivity
  · linarith [le_abs_self M.d1, abs_nonneg M.D1]

/-! ## The example: the Hotelling model of Section 5, Δ = 1, δ = 3/2

WP p.24: "Buyers are uniformly distributed on a line of length (Δ + 2δ). Platform 1 and 2 are
symmetrically located at a distance Δ/2 of the origin of the line ... two other symmetric platforms
(denoted 1' and 2'), located further away from the origin (x = -Δ/2 - δ and x = Δ/2 + δ) and
charging the same, exogenous, price p0 ... buyers incur a quadratic transportation cost d²/2".
Here the line is [-2, 2], the platforms sit at -1/2 and 1/2, the outside platforms at -2 and 2,
p0 = 1/8, so T = p0 + δ(Δ+δ)/2 = 2. `v1 x` is the gross surplus of the buyer at x from platform 1:
what platform 1 free of charge is worth over the best outside platform. -/
def v1 (x : ℝ) : ℝ := 1 / 8 + min ((x + 2) ^ 2) ((x - 2) ^ 2) / 2 - (x + 1 / 2) ^ 2 / 2

def v2 (x : ℝ) : ℝ := 1 / 8 + min ((x + 2) ^ 2) ((x - 2) ^ 2) / 2 - (x - 1 / 2) ^ 2 / 2

/- Buyers with density 1 per unit length, as in WP formulas (25), (26). Total mass 4. -/
def ν0 : Measure (ℝ × ℝ) := (volume.restrict (Icc (-2) 2)).map fun x => (v1 x, v2 x)

/- Sellers: DS(p) = 2 - p on [0, 2] (WP formula (27), A = 2). Total mass 2. -/
def μ0 : Measure ℝ := volume.restrict (Icc 0 2)

instance : IsFiniteMeasure μ0 := by unfold μ0; infer_instance

lemma v1_eq (x : ℝ) : v1 x = min (2 + 3 / 2 * x) (2 - 5 / 2 * x) := by
  unfold v1
  rcases le_total x 0 with h | h
  · rw [min_eq_left (by nlinarith : (x + 2) ^ 2 ≤ (x - 2) ^ 2),
      min_eq_left (by linarith : 2 + 3 / 2 * x ≤ 2 - 5 / 2 * x)]
    ring
  · rw [min_eq_right (by nlinarith : (x - 2) ^ 2 ≤ (x + 2) ^ 2),
      min_eq_right (by linarith : 2 - 5 / 2 * x ≤ 2 + 3 / 2 * x)]
    ring

lemma v2_eq (x : ℝ) : v2 x = min (2 + 5 / 2 * x) (2 - 3 / 2 * x) := by
  unfold v2
  rcases le_total x 0 with h | h
  · rw [min_eq_left (by nlinarith : (x + 2) ^ 2 ≤ (x - 2) ^ 2),
      min_eq_left (by linarith : 2 + 5 / 2 * x ≤ 2 - 3 / 2 * x)]
    ring
  · rw [min_eq_right (by nlinarith : (x - 2) ^ 2 ≤ (x + 2) ^ 2),
      min_eq_right (by linarith : 2 - 3 / 2 * x ≤ 2 + 5 / 2 * x)]
    ring

lemma measurable_v : Measurable fun x => (v1 x, v2 x) := by
  unfold v1 v2; fun_prop

lemma real_Icc_inter_Ioo (a b c d : ℝ) :
    volume.real (Icc a b ∩ Ioo c d) = max 0 (min b d - max a c) := by
  have h : (Icc a b ∩ Ioo c d : Set ℝ) =ᵐ[volume] (Icc a b ∩ Icc c d : Set ℝ) :=
    ae_eq_set_inter (by rfl) Ioo_ae_eq_Icc
  rw [measureReal_congr h, Icc_inter_Icc, Real.volume_real_Icc, max_comm]

/- Quasi-demands of the line, for all real prices. -/
def Dg (p : ℝ) : ℝ := max 0 (min 2 (2 * (2 - p) / 5) - max (-2) (-(2 * (2 - p) / 3)))

def dg (own other : ℝ) : ℝ :=
  max 0 (min 2 (min (2 * (2 - own) / 5) (other - own)) - max (-2) (-(2 * (2 - own) / 3)))

lemma Dhat_ν0 (p : ℝ) : Dhat ν0 p = Dg p := by
  unfold Dhat ν0 Dg
  rw [map_measureReal_apply measurable_v (measurableSet_lt measurable_const measurable_fst),
    measureReal_restrict_apply' measurableSet_Icc, ← real_Icc_inter_Ioo]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo, v1_eq, lt_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3, by linarith, by linarith⟩
  · rintro ⟨h3, h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩

lemma dB_ν0 (own other : ℝ) : dB ν0 own other = dg own other := by
  unfold dB ν0 dg
  have hm : MeasurableSet {b : ℝ × ℝ | max 0 (b.2 - other) < b.1 - own} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [map_measureReal_apply measurable_v hm,
    measureReal_restrict_apply' measurableSet_Icc]
  have : (fun x => (v1 x, v2 x)) ⁻¹' {b : ℝ × ℝ | max 0 (b.2 - other) < b.1 - own} ∩ Icc (-2) 2
      = Icc (-2) 2 ∩ Ioo (-(2 * (2 - own) / 3)) (min (2 * (2 - own) / 5) (other - own)) := by
    have key : ∀ x, v2 x - v1 x = x := fun x => by unfold v1 v2; ring
    ext x
    have k := key x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo, max_lt_iff, lt_min_iff]
    have h1 : (0 < v1 x - own) ↔ -(2 * (2 - own) / 3) < x ∧ x < 2 * (2 - own) / 5 := by
      rw [sub_pos, v1_eq, lt_min_iff]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    have h2 : (v2 x - other < v1 x - own) ↔ x < other - own := by
      constructor <;> intro <;> linarith
    rw [h1, h2]
    tauto
  rw [this, real_Icc_inter_Ioo]

lemma symm_ν0 : Symm ν0 := by
  unfold Symm ν0
  rw [Measure.map_map measurable_swap measurable_v]
  have h1 : (Prod.swap ∘ fun x => (v1 x, v2 x)) = (fun x => (v1 x, v2 x)) ∘ fun x => -x := by
    funext x
    have a : v1 (-x) = v2 x := by
      rw [v1_eq, v2_eq, min_comm]; congr 1 <;> ring
    have b : v2 (-x) = v1 x := by
      rw [v1_eq, v2_eq, min_comm]; congr 1 <;> ring
    simp [a, b]
  rw [h1, ← Measure.map_map measurable_v measurable_neg]
  have h2 : (volume.restrict (Icc (-2 : ℝ) 2)).map (fun x => -x)
      = volume.restrict (Icc (-2 : ℝ) 2) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Icc (a := (-2 : ℝ)) (b := 2))
    have e : Neg.neg ⁻¹' Icc (-2 : ℝ) 2 = Icc (-2) 2 := by
      ext x; simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [e] at this
    exact this.map_eq
  rw [h2]

lemma DS_μ0 (p : ℝ) : DS μ0 p = max 0 (2 - max 0 p) := by
  unfold DS μ0
  rw [measureReal_restrict_apply' measurableSet_Icc]
  have h : (Ioi p ∩ Icc 0 2 : Set ℝ) =ᵐ[volume] (Icc p 2 ∩ Icc 0 2 : Set ℝ) := by
    have e : (Ioi p ∩ Icc 0 2 : Set ℝ) = Ioc p 2 ∩ Icc 0 2 := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨⟨a, c⟩, b, c⟩
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    rw [e]
    exact ae_eq_set_inter Ioc_ae_eq_Icc (by rfl)
  rw [measureReal_congr h, Icc_inter_Icc, Real.volume_real_Icc, max_comm]
  simp [max_comm]

/-! ### Integrals of step functions against the sellers' distribution -/

/- Mass of sellers above a. -/
def mass (a : ℝ) : ℝ := max 0 (2 - max 0 a)

lemma integral_step (α β γ a a' : ℝ) :
    ∫ b, (α + (Ioi a).indicator (fun _ => β) b + (Ioi a').indicator (fun _ => γ) b) ∂μ0
      = 2 * α + mass a * β + mass a' * γ := by
  have hi1 : ∀ (c x : ℝ), Integrable ((Ioi x).indicator fun _ : ℝ => c) μ0 := fun c x =>
    (integrable_const c).indicator measurableSet_Ioi
  have hv : ∀ (c x : ℝ), ∫ b, (Ioi x).indicator (fun _ => c) b ∂μ0 = mass x * c := by
    intro c x
    rw [integral_indicator_const c measurableSet_Ioi, smul_eq_mul]
    have := DS_μ0 x
    unfold DS at this
    rw [this]
    rfl
  have hc : ∫ _, α ∂μ0 = 2 * α := by
    rw [integral_const, smul_eq_mul]
    unfold μ0
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc]
    norm_num
  rw [integral_add, integral_add, hc, hv, hv]
  · exact integrable_const _
  · exact hi1 _ _
  · exact (integrable_const _).add (hi1 _ _)
  · exact hi1 _ _

lemma mass_of_mem {a : ℝ} (h0 : 0 ≤ a) (h2 : a ≤ 2) : mass a = 2 - a := by
  unfold mass
  rw [max_eq_right h0, max_eq_right (by linarith)]

lemma ae_ne_μ0 (a : ℝ) : ∀ᵐ b ∂μ0, b ≠ a := by
  unfold μ0
  exact ae_restrict_of_ae (Measure.ae_ne volume a)

lemma ae_mem_μ0 : ∀ᵐ b ∂μ0, b ∈ Icc (0 : ℝ) 2 := by
  unfold μ0
  exact ae_restrict_mem measurableSet_Icc

/- To bound the volume it suffices to bound the transactions of every optimal choice, at all
seller types but three. -/
lemma Vhi_le (M : Market) (g : ℝ → ℝ) (x y z : ℝ) (hg : Integrable g μ0)
    (h : ∀ b, 0 ≤ b → b ≤ 2 → b ≠ x → b ≠ y → b ≠ z →
      0 ≤ g b ∧ ∀ c, Optimal M b c → trans1 M c ≤ g b) :
    Vhi μ0 M ≤ ∫ b, g b ∂μ0 := by
  unfold Vhi
  refine integral_mono_of_nonneg (ae_of_all _ (hi_nonneg M)) hg ?_
  filter_upwards [ae_mem_μ0, ae_ne_μ0 x, ae_ne_μ0 y, ae_ne_μ0 z] with b hb hx hy hz
  obtain ⟨h1, h2⟩ := h b hb.1 hb.2 hx hy hz
  exact hi_le M b _ h1 h2

lemma integrable_step (α β γ a a' : ℝ) : Integrable
    (fun b => α + (Ioi a).indicator (fun _ => β) b + (Ioi a').indicator (fun _ => γ) b) μ0 :=
  ((integrable_const α).add ((integrable_const β).indicator measurableSet_Ioi)).add
    ((integrable_const γ).indicator measurableSet_Ioi)

/-! ### Closed forms of the demands near the equilibrium -/

lemma Dg_eq {p : ℝ} (h1 : -1 ≤ p) (h2 : p ≤ 2) : Dg p = 16 * (2 - p) / 15 := by
  unfold Dg
  have a : min 2 (2 * (2 - p) / 5) = 2 * (2 - p) / 5 := min_eq_right (by linarith)
  have b : max (-2) (-(2 * (2 - p) / 3)) = -(2 * (2 - p) / 3) := max_eq_right (by linarith)
  rw [a, b, max_eq_right (by linarith)]
  ring

lemma Dg_le (p : ℝ) : Dg p ≤ max 0 (16 * (2 - p) / 15) := by
  unfold Dg
  refine max_le_max le_rfl ?_
  have a := min_le_right 2 (2 * (2 - p) / 5)
  have b := le_max_right (-2) (-(2 * (2 - p) / 3))
  linarith

lemma Dg_nonneg (p : ℝ) : 0 ≤ Dg p := le_max_left _ _

lemma dg_nonneg (a b : ℝ) : 0 ≤ dg a b := le_max_left _ _

/- Inequality (10), WP p.13: "dBi ≤ DBi". -/
lemma dg_le_Dg (a b : ℝ) : dg a b ≤ Dg a := by
  unfold dg Dg
  exact max_le_max le_rfl (sub_le_sub_right (min_le_min le_rfl (min_le_left _ _)) _)

/- Platform 1 more expensive for buyers by e, interior. -/
lemma dg_dear {q e y : ℝ} (hy : y = 2 - q) (hy2 : y ≤ 2) (he : 0 ≤ e) (he2 : e ≤ 2 * y / 5) :
    dg (q + e) q = 2 * y / 3 - 5 * e / 3 := by
  have hq : q = 2 - y := by linarith
  unfold dg
  have a : min (2 * (2 - (q + e)) / 5) (q - (q + e)) = -e := by
    rw [min_eq_right (by linarith)]; ring
  have a' : min 2 (-e) = -e := min_eq_right (by linarith)
  have b : max (-2) (-(2 * (2 - (q + e)) / 3)) = -(2 * (2 - (q + e)) / 3) :=
    max_eq_right (by linarith)
  rw [a, a', b, max_eq_right (by linarith)]
  linarith

lemma dg_rival_dear {q e y : ℝ} (hy : y = 2 - q) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (he : 0 ≤ e)
    (he2 : e ≤ 2 * y / 5) : dg q (q + e) = 2 * y / 3 + e := by
  have hq : q = 2 - y := by linarith
  unfold dg
  have a : min (2 * (2 - q) / 5) (q + e - q) = e := by
    rw [min_eq_right (by linarith)]; ring
  have a' : min 2 e = e := min_eq_right (by linarith)
  have b : max (-2) (-(2 * (2 - q) / 3)) = -(2 * (2 - q) / 3) := max_eq_right (by linarith)
  rw [a, a', b, max_eq_right (by linarith)]
  linarith

/- Platform 1 cheaper for buyers by f, interior. -/
lemma dg_cheap {q f y : ℝ} (hy : y = 2 - q) (hy1 : 1 ≤ y) (hf : 0 ≤ f) (hf2 : f ≤ 2 * y / 3)
    (hf3 : y + f ≤ 3) : dg (q - f) q = 2 * y / 3 + 5 * f / 3 := by
  have hq : q = 2 - y := by linarith
  unfold dg
  have a : min (2 * (2 - (q - f)) / 5) (q - (q - f)) = f := by
    rw [min_eq_right (by linarith)]; ring
  have a' : min 2 f = f := min_eq_right (by linarith)
  have b : max (-2) (-(2 * (2 - (q - f)) / 3)) = -(2 * (2 - (q - f)) / 3) :=
    max_eq_right (by linarith)
  rw [a, a', b, max_eq_right (by linarith)]
  linarith

lemma dg_rival_cheap {q f y : ℝ} (hy : y = 2 - q) (hy2 : y ≤ 2) (hf : 0 ≤ f)
    (hf2 : f ≤ 2 * y / 3) : dg q (q - f) = 2 * y / 3 - f := by
  have hq : q = 2 - y := by linarith
  unfold dg
  have a : min (2 * (2 - q) / 5) (q - f - q) = -f := by
    rw [min_eq_right (by linarith)]; ring
  have a' : min 2 (-f) = -f := min_eq_right (by linarith)
  have b : max (-2) (-(2 * (2 - q) / 3)) = -(2 * (2 - q) / 3) := max_eq_right (by linarith)
  rw [a, a', b, max_eq_right (by linarith)]
  linarith

/-! ## The equilibrium of the example, for every captive mass in [0, 5/99]

Below q = 2 - y is the buyer price, 1 - q = y - 1 the seller price, θ the captive mass. The first
order condition is 8y² + (27θ - 12)y - 45θ + 9θ² = 0. -/

structure Eqm (y θ : ℝ) : Prop where
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 5 / 99
  y0 : 3 / 2 ≤ y
  y1 : y ≤ 50 / 33
  foc : 8 * y ^ 2 + (27 * θ - 12) * y - 45 * θ + 9 * θ ^ 2 = 0

/- The market at the candidate prices and after a deviation of platform 1 to buyer price r. -/
def M0 (θ q r : ℝ) : Market := market ν0 θ r (1 - r) q (1 - q)

lemma M0_eq (θ q r : ℝ) : M0 θ q r =
    ⟨1 - r, 1 - q, Dg r + θ, Dg q + θ, dg r q + θ, dg q r + θ⟩ := by
  unfold M0 market
  simp only [Dhat_ν0, dB_ν0]

section BestReply

variable {y θ q : ℝ}

/- The volume of each association at the candidate: (d + θ) DS = (2y/3 + θ)(3 - y). -/
lemma volume_at (h : Eqm y θ) (hq : y = 2 - q) :
    Vlo μ0 (M0 θ q q) = (2 * y / 3 + θ) * (3 - y) ∧
      Vhi μ0 (M0 θ q q) = (2 * y / 3 + θ) * (3 - y) := by
  obtain ⟨t0, t1, y0, y1, _⟩ := h
  have hD : Dg q = 16 * y / 15 := by rw [Dg_eq (by linarith) (by linarith), hq]
  have hd : dg q q = 2 * y / 3 := by
    have := dg_dear (q := q) (e := 0) hq (by linarith) le_rfl (by linarith)
    simpa using this
  have hM : M0 θ q q = ⟨y - 1, y - 1, 16 * y / 15 + θ, 16 * y / 15 + θ,
      2 * y / 3 + θ, 2 * y / 3 + θ⟩ := by
    rw [M0_eq, hD, hd, show 1 - q = y - 1 by linarith]
  have key : ∀ᵐ b ∂μ0,
      hi (M0 θ q q) b = 0 + (Ioi (y - 1)).indicator (fun _ => 2 * y / 3 + θ) b
          + (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b ∧
      lo (M0 θ q q) b = 0 + (Ioi (y - 1)).indicator (fun _ => 2 * y / 3 + θ) b
          + (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b := by
    filter_upwards [ae_ne_μ0 (y - 1)] with b hb
    have z : (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b = 0 := by simp [indicator_apply]
    rw [z, hM]
    have hD0 : 0 < 16 * y / 15 + θ := by linarith
    have hd0 : 0 < 2 * y / 3 + θ := by linarith
    have hW : 16 * y / 15 + θ < 2 * (2 * y / 3 + θ) := by linarith
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · have n : b - (y - 1) < 0 := by linarith
      have := hi_lo_of_strict ⟨y - 1, y - 1, 16 * y / 15 + θ, 16 * y / 15 + θ,
        2 * y / 3 + θ, 2 * y / 3 + θ⟩ b .none (by
          intro c hc
          cases c <;> simp only [surplus]
          · exact absurd rfl hc
          · exact mul_neg_of_neg_of_pos n hD0
          · exact mul_neg_of_neg_of_pos n hD0
          · linarith [mul_neg_of_neg_of_pos n hd0]) (le_refl _)
      rw [indicator_of_notMem (by simpa using hb'.le)]
      simpa [trans1] using this
    · have p : 0 < b - (y - 1) := by linarith
      have := hi_lo_of_strict ⟨y - 1, y - 1, 16 * y / 15 + θ, 16 * y / 15 + θ,
        2 * y / 3 + θ, 2 * y / 3 + θ⟩ b .both (by
          intro c hc
          have a := mul_pos p hd0
          have a' := mul_lt_mul_of_pos_left hW p
          cases c <;> simp only [surplus]
          · linarith
          · linarith
          · linarith
          · exact absurd rfl hc) (by simpa [trans1] using hd0.le)
      rw [indicator_of_mem (by simpa using hb')]
      simpa [trans1] using this
  have hm : mass (y - 1) = 3 - y := by
    rw [mass_of_mem (by linarith) (by linarith)]; ring
  constructor
  · unfold Vlo
    rw [integral_congr_ae (key.mono fun b hb => hb.2), integral_step, hm]
    ring
  · unfold Vhi
    rw [integral_congr_ae (key.mono fun b hb => hb.1), integral_step, hm]
    ring

/- (A) 0 < e ≤ pS. -/
lemma caseA (h : Eqm y θ) (hq : y = 2 - q) (e : ℝ) (he : 0 < e) (he2 : e ≤ y - 1) :
    Vhi μ0 (M0 θ q (q + e)) < (2 * y / 3 + θ) * (3 - y) := by
  obtain ⟨t0, t1, y0, y1, foc⟩ := h
  have he3 : e ≤ 2 * y / 5 := by linarith
  have hD1 : Dg (q + e) = 16 * (y - e) / 15 := by
    rw [Dg_eq (by linarith) (by linarith), show 2 - (q + e) = y - e by linarith]
  have hD2 : Dg q = 16 * y / 15 := by rw [Dg_eq (by linarith) (by linarith), hq]
  have hM : M0 θ q (q + e) = ⟨y - 1 - e, y - 1, 16 * (y - e) / 15 + θ, 16 * y / 15 + θ,
      2 * y / 3 - 5 * e / 3 + θ, 2 * y / 3 + e + θ⟩ := by
    rw [M0_eq, hD1, hD2, dg_dear hq (by linarith) he.le he3,
      dg_rival_dear hq (by linarith) (by linarith) he.le he3,
      show 1 - (q + e) = y - 1 - e by linarith, show 1 - q = y - 1 by linarith]
  set D1 := 16 * (y - e) / 15 + θ with hD1'
  set d1 := 2 * y / 3 - 5 * e / 3 + θ with hd1'
  set U := 2 * y / 5 + 3 * e / 5 with hU
  set W := 4 * y / 15 + θ + 2 * e / 5 with hW
  set bh := y - 1 + e * U / W with hbh
  have hW0 : 0 < W := by rw [hW]; linarith
  have hU0 : 0 < U := by rw [hU]; linarith
  have hUD : D1 - d1 = U := by rw [hD1', hd1', hU]; ring
  have hWd : 2 * y / 3 + e + θ = U + W := by rw [hU, hW]; ring
  have hd10 : 0 ≤ d1 := by rw [hd1']; linarith
  have hD10 : 0 ≤ D1 := by linarith
  have hbh0 : y - 1 ≤ bh := by
    have : 0 ≤ e * U / W := by positivity
    rw [hbh]; linarith
  have hbh2 : bh ≤ 2 := by
    have : e * U / W ≤ 3 - y := by
      rw [div_le_iff₀ hW0, hU, hW]
      nlinarith [mul_le_mul_of_nonneg_left he2 he.le, mul_nonneg he.le t0]
    rw [hbh]; linarith
  have hbound : Vhi μ0 (M0 θ q (q + e)) ≤ d1 * (3 - y + e) + U * (e + e * U / W) := by
    have hle := Vhi_le (M0 θ q (q + e))
      (fun b => 0 + (Ioi (y - 1 - e)).indicator (fun _ => D1) b
        + (Ioi bh).indicator (fun _ => d1 - D1) b) (y - 1 - e) (y - 1) bh
      (integrable_step _ _ _ _ _) ?_
    · rw [integral_step, mass_of_mem (by linarith) (by linarith),
        mass_of_mem (by linarith) hbh2] at hle
      refine hle.trans (le_of_eq ?_)
      rw [← hUD, hbh, ← hUD]; ring
    intro b _ _ h1 _ h3
    rw [hM]
    rcases lt_or_gt_of_ne h1 with hb | hb
    · have n1 : b - (y - 1 - e) < 0 := by linarith
      have n2 : b - (y - 1) < 0 := by linarith
      rw [indicator_of_notMem (by simpa using hb.le), indicator_of_notMem (by
        rw [mem_Ioi]; linarith)]
      refine ⟨by simp, fun c hc => ?_⟩
      have h0 := hc .none
      cases c <;> simp only [surplus, trans1] at h0 ⊢
      · simp
      · exact absurd h0 (not_le.2 (mul_neg_of_neg_of_pos n1 (by rw [hD1']; linarith)))
      · simp
      · have a : (b - (y - 1 - e)) * d1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg n1.le hd10
        have a' : (b - (y - 1)) * (2 * y / 3 + e + θ) < 0 :=
          mul_neg_of_neg_of_pos n2 (by linarith)
        exact absurd h0 (not_le.2 (by linarith))
    · rw [indicator_of_mem (by simpa using hb)]
      rcases lt_or_gt_of_ne h3 with hb3 | hb3
      · rw [indicator_of_notMem (by simpa using hb3.le)]
        refine ⟨by simpa using hD10, fun c _ => ?_⟩
        cases c <;> simp only [trans1] <;> linarith
      · rw [indicator_of_mem (by simpa using hb3)]
        have hg : 0 + D1 + (d1 - D1) = d1 := by ring
        rw [hg]
        refine ⟨hd10, fun c hc => ?_⟩
        have hb4 := hc .both
        cases c <;> simp only [surplus, trans1] at hb4 ⊢
        · exact hd10
        · have key : (b - (y - 1 - e)) * d1 + (b - (y - 1)) * (2 * y / 3 + e + θ)
              - (b - (y - 1 - e)) * D1 = (b - bh) * W := by
            have : bh * W = (y - 1) * W + e * U := by rw [hbh]; field_simp
            rw [hWd, show D1 = d1 + U by linarith]
            linear_combination this
          have : 0 < (b - bh) * W := mul_pos (by linarith) hW0
          exact absurd hb4 (not_le.2 (by linarith))
        · exact hd10
        · exact le_rfl
  refine lt_of_le_of_lt hbound ?_
  have goal : d1 * (3 - y + e) * W + U * e * (W + U) < (2 * y / 3 + θ) * (3 - y) * W := by
    have id : (2 * y / 3 + θ) * (3 - y) * W - (d1 * (3 - y + e) * W + U * e * (W + U))
        = e ^ 2 * (2 + 2 * θ / 3 + e / 15 - 58 * y / 45) := by
      rw [hd1', hU, hW]
      linear_combination (-(e / 9)) * foc
    have : 0 < e ^ 2 * (2 + 2 * θ / 3 + e / 15 - 58 * y / 45) :=
      mul_pos (by positivity) (by linarith)
    linarith
  have e1 : d1 * (3 - y + e) + U * (e + e * U / W)
      = (d1 * (3 - y + e) * W + U * e * (W + U)) / W := by
    field_simp
  rw [e1, div_lt_iff₀ hW0]
  exact goal

/- The market when platform 1 charges buyers e more than the rival, interior part. -/
lemma M0_dear (h : Eqm y θ) (hq : y = 2 - q) (e : ℝ) (he : 0 ≤ e) (he3 : e ≤ 2 * y / 5) :
    M0 θ q (q + e) = ⟨y - 1 - e, y - 1, 16 * (y - e) / 15 + θ, 16 * y / 15 + θ,
      2 * y / 3 - 5 * e / 3 + θ, 2 * y / 3 + e + θ⟩ := by
  obtain ⟨_, _, y0, y1, _⟩ := h
  have hD1 : Dg (q + e) = 16 * (y - e) / 15 := by
    rw [Dg_eq (by linarith) (by linarith), show 2 - (q + e) = y - e by linarith]
  have hD2 : Dg q = 16 * y / 15 := by rw [Dg_eq (by linarith) (by linarith), hq]
  rw [M0_eq, hD1, hD2, dg_dear hq (by linarith) he he3,
    dg_rival_dear hq (by linarith) (by linarith) he he3,
    show 1 - (q + e) = y - 1 - e by linarith, show 1 - q = y - 1 by linarith]

/- The inequality of case (B): F(e) = F(pS) + (e - pS) Q with F(pS) > 0 (the value of case (A) at
its end) and Q > 0. -/
lemma ineqB (y θ e : ℝ) (t0 : 0 ≤ θ) (y0 : 3 / 2 ≤ y) (y1 : y ≤ 50 / 33)
    (foc : 8 * y ^ 2 + (27 * θ - 12) * y - 45 * θ + 9 * θ ^ 2 = 0) (he : y - 1 < e)
    (he3 : e ≤ 2 * y / 5) :
    (2 * (2 * y / 3 - 5 * e / 3 + θ) + (2 * y / 5 + 3 * e / 5) * (y - 1))
          * (4 * y / 15 + θ + 2 * e / 5) + e * (2 * y / 5 + 3 * e / 5) ^ 2
      < (2 * y / 3 + θ) * (3 - y) * (4 * y / 15 + θ + 2 * e / 5) := by
  have e0 : 0 < e := by linarith
  /- F(e) = F(pS) + (e - pS) Q with F(pS) > 0 (the value of case (A) at its end) and Q > 0 -/
  obtain ⟨z, hz⟩ : ∃ z, z = y - 1 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c, c = 2 / 5 * (16 / 15 * y * (1 - y) + θ * (1 - y))
      + (59 / 15 - 3 * y / 5) * (4 * y / 15 + θ) - (2 * y / 5) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = 2 / 5 * (59 / 15 - 3 * y / 5) - 6 / 5 * (2 * y / 5) := ⟨_, rfl⟩
  have split : (2 * y / 3 + θ) * (3 - y) * (4 * y / 15 + θ + 2 * e / 5)
      - ((2 * (2 * y / 3 - 5 * e / 3 + θ) + (2 * y / 5 + 3 * e / 5) * z)
          * (4 * y / 15 + θ + 2 * e / 5) + e * (2 * y / 5 + 3 * e / 5) ^ 2)
      = z ^ 2 * (2 + 2 * θ / 3 + z / 15 - 58 * y / 45)
        + (e - z) * (c1 + c2 * (e + z) - 9 / 25 * (e ^ 2 + e * z + z ^ 2)) := by
    rw [hc1, hc2, hz]; linear_combination (-((y - 1) / 9)) * foc
  have z0 : 1 / 2 ≤ z := by linarith
  have h1 : 0 < z ^ 2 * (2 + 2 * θ / 3 + z / 15 - 58 * y / 45) :=
    mul_pos (by positivity) (by linarith)
  have k1 : 1 / 2 ≤ c1 := by
    rw [hc1]
    nlinarith [mul_nonneg (by linarith : 0 ≤ y - 3 / 2) (by linarith : 0 ≤ 50 / 33 - y),
      mul_nonneg t0 (by linarith : 0 ≤ y - 3 / 2), mul_nonneg t0 (by linarith : 0 ≤ 50 / 33 - y)]
  have k2 : 2 / 5 ≤ c2 := by rw [hc2]; linarith
  have k3 : 2 / 5 ≤ c2 * (e + z) := by
    have := mul_le_mul k2 (by linarith : (1:ℝ) ≤ e + z) zero_le_one (by linarith)
    linarith
  have ez : e ≤ 61 / 100 := by linarith
  have zz : z ≤ 52 / 100 := by linarith
  have k4 : e ^ 2 + e * z + z ^ 2 ≤ (61 / 100) ^ 2 + 61 / 100 * (52 / 100) + (52 / 100) ^ 2 := by
    have a := pow_le_pow_left₀ e0.le ez 2
    have b := pow_le_pow_left₀ (by linarith : 0 ≤ z) zz 2
    have c := mul_le_mul ez zz (by linarith) (by norm_num)
    linarith
  have h2 : 0 ≤ (e - z) * (c1 + c2 * (e + z) - 9 / 25 * (e ^ 2 + e * z + z ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 := add_pos_of_pos_of_nonneg h1 h2
  rw [← split, hz] at h3
  exact sub_pos.1 h3

/- (B) pS < e ≤ 2y/5: platform 1's seller price is negative. -/
lemma caseB (h : Eqm y θ) (hq : y = 2 - q) (e : ℝ) (he : y - 1 < e) (he3 : e ≤ 2 * y / 5) :
    Vhi μ0 (M0 θ q (q + e)) < (2 * y / 3 + θ) * (3 - y) := by
  have hE := h
  obtain ⟨t0, t1, y0, y1, foc⟩ := h
  have e0 : 0 < e := by linarith
  have hM := M0_dear hE hq e e0.le he3
  set D1 := 16 * (y - e) / 15 + θ with hD1'
  set d1 := 2 * y / 3 - 5 * e / 3 + θ with hd1'
  set U := 2 * y / 5 + 3 * e / 5 with hU
  set W := 4 * y / 15 + θ + 2 * e / 5 with hW
  set bh := y - 1 + e * U / W with hbh
  have hW0 : 0 < W := by rw [hW]; linarith
  have hU0 : 0 < U := by rw [hU]; linarith
  have hUD : D1 - d1 = U := by rw [hD1', hd1', hU]; ring
  have hWd : 2 * y / 3 + e + θ = U + W := by rw [hU, hW]; ring
  have hd10 : 0 ≤ d1 := by rw [hd1']; linarith
  have hD10 : 0 ≤ D1 := by linarith
  have hbh0 : 0 ≤ bh := by
    have : 0 ≤ e * U / W := by positivity
    rw [hbh]; linarith
  have hbh2 : bh ≤ 2 := by
    have : e * U / W ≤ 3 - y := by
      rw [div_le_iff₀ hW0, hU, hW]
      have a : y - 1 ≤ e := he.le
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * y / 5 - e) e0.le,
        mul_nonneg (by linarith : 0 ≤ 2 * y / 5 - e) (by linarith : 0 ≤ y),
        mul_nonneg e0.le t0]
    rw [hbh]; linarith
  have hbound : Vhi μ0 (M0 θ q (q + e)) ≤ 2 * d1 + U * bh := by
    have hle := Vhi_le (M0 θ q (q + e))
      (fun b => D1 + (Ioi bh).indicator (fun _ => d1 - D1) b
        + (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b) bh bh bh
      (integrable_step _ _ _ _ _) ?_
    · rw [integral_step, mass_of_mem hbh0 hbh2] at hle
      refine hle.trans (le_of_eq ?_)
      rw [← hUD]; ring
    intro b hb0 _ h1 _ _
    have z : (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b = 0 := by simp [indicator_apply]
    rw [z, add_zero, hM]
    rcases lt_or_gt_of_ne h1 with hb3 | hb3
    · rw [indicator_of_notMem (by simpa using hb3.le), add_zero]
      refine ⟨hD10, fun c _ => ?_⟩
      cases c <;> simp only [trans1] <;> linarith
    · rw [indicator_of_mem (by simpa using hb3)]
      have hg : D1 + (d1 - D1) = d1 := by ring
      rw [hg]
      refine ⟨hd10, fun c hc => ?_⟩
      have hb4 := hc .both
      cases c <;> simp only [surplus, trans1] at hb4 ⊢
      · exact hd10
      · have key : (b - (y - 1 - e)) * d1 + (b - (y - 1)) * (2 * y / 3 + e + θ)
            - (b - (y - 1 - e)) * D1 = (b - bh) * W := by
          have : bh * W = (y - 1) * W + e * U := by rw [hbh]; field_simp
          rw [hWd, show D1 = d1 + U by linarith]
          linear_combination this
        have : 0 < (b - bh) * W := mul_pos (by linarith) hW0
        exact absurd hb4 (not_le.2 (by linarith))
      · exact hd10
      · exact le_rfl
  refine lt_of_le_of_lt hbound ?_
  have e1 : 2 * d1 + U * bh = ((2 * d1 + U * (y - 1)) * W + e * U ^ 2) / W := by
    rw [hbh]; field_simp; ring
  rw [e1, div_lt_iff₀ hW0, hd1', hU, hW]
  exact ineqB y θ e t0 y0 y1 foc he he3

/- (C) e > 2y/5: only captive buyers are left to platform 1 when the seller takes both. -/
lemma caseC (h : Eqm y θ) (hq : y = 2 - q) (e : ℝ) (he : 2 * y / 5 < e) :
    Vhi μ0 (M0 θ q (q + e)) < (2 * y / 3 + θ) * (3 - y) := by
  obtain ⟨t0, t1, y0, y1, foc⟩ := h
  have e0 : 0 < e := by linarith
  set G := Dg (q + e) with hG
  set D2 := 16 * y / 15 + θ with hD2'
  have hd1 : dg (q + e) q = 0 := by
    unfold dg
    refine max_eq_left ?_
    have a : min 2 (min (2 * (2 - (q + e)) / 5) (q - (q + e))) ≤ -e :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    have b := le_max_right (-2) (-(2 * (2 - (q + e)) / 3))
    linarith
  have hd2 : dg q (q + e) = 16 * y / 15 := by
    unfold dg
    have a : min (2 * (2 - q) / 5) (q + e - q) = 2 * y / 5 := by
      rw [min_eq_left (by linarith), ← hq]
    have a' : min 2 (2 * y / 5) = 2 * y / 5 := min_eq_right (by linarith)
    have b : max (-2) (-(2 * (2 - q) / 3)) = -(2 * y / 3) := by
      rw [max_eq_right (by linarith), ← hq]
    rw [a, a', b, max_eq_right (by linarith)]
    ring
  have hD2 : Dg q = 16 * y / 15 := by rw [Dg_eq (by linarith) (by linarith), hq]
  have hM : M0 θ q (q + e) = ⟨y - 1 - e, y - 1, G + θ, D2, θ, D2⟩ := by
    rw [M0_eq, hd1, hd2, hD2, ← hG, show 1 - (q + e) = y - 1 - e by linarith,
      show 1 - q = y - 1 by linarith, zero_add]
  have hG0 : 0 ≤ G := Dg_nonneg _
  have hGl : G ≤ max 0 (16 * (y - e) / 15) := by
    have := Dg_le (q + e)
    rwa [show 2 - (q + e) = y - e by linarith] at this
  have hG1 : G ≤ 16 * y / 25 := hGl.trans (max_le (by linarith) (by linarith))
  have hDG : 0 < D2 - G := by rw [hD2']; linarith
  set b1 := y - 1 + e * G / (D2 - G) with hb1
  have hb10 : 0 ≤ b1 := by
    have : 0 ≤ e * G / (D2 - G) := by positivity
    rw [hb1]; linarith
  have hGb : G * b1 ≤ G * (y - 1 + 15 * G / 16) := by
    rcases eq_or_lt_of_le hG0 with hz | hz
    · rw [← hz]; simp
    refine mul_le_mul_of_nonneg_left ?_ hG0
    have hGe : G ≤ 16 * (y - e) / 15 := by
      rcases le_max_iff.1 hGl with h1 | h1
      · exact absurd h1 (not_le.2 hz)
      · exact h1
    have : e * G / (D2 - G) ≤ 15 * G / 16 := by
      rw [div_le_iff₀ hDG]
      have : 16 * e / 15 ≤ D2 - G := by rw [hD2']; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 15 * G / 16)]
    rw [hb1]; linarith
  have hbound : Vhi μ0 (M0 θ q (q + e)) ≤ 2 * θ + G * b1 := by
    have hle := Vhi_le (M0 θ q (q + e))
      (fun b => (G + θ) + (Ioi b1).indicator (fun _ => -G) b
        + (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b) b1 b1 b1
      (integrable_step _ _ _ _ _) ?_
    · rw [integral_step] at hle
      refine hle.trans ?_
      have : 2 - b1 ≤ mass b1 := by
        unfold mass
        rw [max_eq_right hb10]
        exact le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left this hG0]
    intro b _ _ h1 _ _
    have z : (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b = 0 := by simp [indicator_apply]
    rw [z, add_zero, hM]
    rcases lt_or_gt_of_ne h1 with hb3 | hb3
    · rw [indicator_of_notMem (by simpa using hb3.le), add_zero]
      refine ⟨by linarith, fun c _ => ?_⟩
      cases c <;> simp only [trans1] <;> linarith
    · rw [indicator_of_mem (by simpa using hb3)]
      have hg : G + θ + -G = θ := by ring
      rw [hg]
      refine ⟨t0, fun c hc => ?_⟩
      have hb4 := hc .both
      cases c <;> simp only [surplus, trans1] at hb4 ⊢
      · exact t0
      · have key : (b - (y - 1 - e)) * θ + (b - (y - 1)) * D2 - (b - (y - 1 - e)) * (G + θ)
            = (b - b1) * (D2 - G) := by
          have : b1 * (D2 - G) = (y - 1) * (D2 - G) + e * G := by rw [hb1]; field_simp
          linear_combination this
        have : 0 < (b - b1) * (D2 - G) := mul_pos (by linarith) hDG
        exact absurd hb4 (not_le.2 (by linarith))
      · exact t0
      · exact le_rfl
  refine lt_of_le_of_lt hbound ?_
  have h1 : G * (y - 1 + 15 * G / 16) ≤ 16 * y / 25 * (y - 1 + 3 * y / 5) :=
    mul_le_mul hG1 (by linarith) (by linarith) (by linarith)
  have h2 : 2 * θ + 16 * y / 25 * (y - 1 + 3 * y / 5) < (2 * y / 3 + θ) * (3 - y) := by
    nlinarith [mul_nonneg t0 (by linarith : 0 ≤ 50 / 33 - y),
      mul_nonneg (by linarith : 0 ≤ y - 3 / 2) (by linarith : 0 ≤ 50 / 33 - y)]
  linarith

/- (D) platform 1 charges buyers f < 19/20 less than the rival. -/
lemma caseD (h : Eqm y θ) (hq : y = 2 - q) (f : ℝ) (hf : 0 < f) (hf2 : f < 19 / 20) :
    Vhi μ0 (M0 θ q (q - f)) < (2 * y / 3 + θ) * (3 - y) := by
  obtain ⟨t0, t1, y0, y1, foc⟩ := h
  set D1 := 16 * (y + f) / 15 + θ with hD1'
  set D2 := 16 * y / 15 + θ with hD2'
  set d1 := 2 * y / 3 + 5 * f / 3 + θ with hd1'
  set d2 := 2 * y / 3 - f + θ with hd2'
  set W := 4 * y / 15 + θ + 2 * f / 3 with hW
  have hM : M0 θ q (q - f) = ⟨y - 1 + f, y - 1, D1, D2, d1, d2⟩ := by
    have h1 : Dg (q - f) = 16 * (y + f) / 15 := by
      rw [Dg_eq (by linarith) (by linarith), show 2 - (q - f) = y + f by linarith]
    have h2 : Dg q = 16 * y / 15 := by rw [Dg_eq (by linarith) (by linarith), hq]
    rw [M0_eq, h1, h2, dg_cheap hq (by linarith) hf.le (by linarith) (by linarith),
      dg_rival_cheap hq (by linarith) hf.le (by linarith),
      show 1 - (q - f) = y - 1 + f by linarith, show 1 - q = y - 1 by linarith]
  set bh := y - 1 + f * d1 / W with hbh
  have hW0 : 0 < W := by rw [hW]; linarith
  have hd10 : 0 < d1 := by rw [hd1']; linarith
  have hD10 : 0 < D1 := by rw [hD1']; linarith
  have hd20 : 0 < d2 := by rw [hd2']; linarith
  have hU0 : 0 < D1 - d1 := by rw [hD1', hd1']; linarith
  have hUd : D1 - d1 ≤ d2 := by rw [hD1', hd1', hd2']; linarith
  have hWd : W ≤ d1 := by rw [hW, hd1']; linarith
  have hbh1 : y - 1 + f ≤ bh := by
    have : f ≤ f * d1 / W := by
      rw [le_div_iff₀ hW0]; exact mul_le_mul_of_nonneg_left hWd hf.le
    rw [hbh]; linarith
  have hbound : Vhi μ0 (M0 θ q (q - f)) ≤ mass bh * d1 := by
    have hle := Vhi_le (M0 θ q (q - f))
      (fun b => 0 + (Ioi bh).indicator (fun _ => d1) b
        + (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b) (y - 1) (y - 1 + f) bh
      (integrable_step _ _ _ _ _) ?_
    · rw [integral_step] at hle
      refine hle.trans (le_of_eq ?_)
      ring
    intro b _ _ h1 h2 h3
    have z : (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b = 0 := by simp [indicator_apply]
    rw [z, add_zero, zero_add, hM]
    have hg0 : 0 ≤ (Ioi bh).indicator (fun _ => d1) b := indicator_nonneg (fun _ _ => hd10.le) b
    refine ⟨hg0, fun c hc => ?_⟩
    have hn := hc .none
    have htwo := hc .two
    have hboth := hc .both
    /- affiliation with platform 1 only is never optimal above pS of the rival -/
    have one_no : y - 1 < b → c ≠ .one := by
      intro hb hco
      subst hco
      simp only [surplus] at hn hboth
      rcases lt_or_gt_of_ne h2 with hb' | hb'
      · exact absurd hn (not_le.2 (mul_neg_of_neg_of_pos (by linarith) hD10))
      · have a : (b - (y - 1 + f)) * (D1 - d1) ≤ (b - (y - 1 + f)) * d2 :=
          mul_le_mul_of_nonneg_left hUd (by linarith)
        have a' : (b - (y - 1 + f)) * d2 < (b - (y - 1)) * d2 :=
          mul_lt_mul_of_pos_right (by linarith) hd20
        exact absurd hboth (not_le.2 (by linarith))
    rcases lt_or_gt_of_ne h1 with hb | hb
    · have n1 : b - (y - 1 + f) < 0 := by linarith
      have n2 : b - (y - 1) < 0 := by linarith
      cases c <;> simp only [surplus, trans1] at hn ⊢
      · exact hg0
      · exact absurd hn (not_le.2 (mul_neg_of_neg_of_pos n1 hD10))
      · exact hg0
      · have a := mul_neg_of_neg_of_pos n1 hd10
        have a' := mul_neg_of_neg_of_pos n2 hd20
        exact absurd hn (not_le.2 (by linarith))
    · rcases lt_or_gt_of_ne h3 with hb3 | hb3
      · cases c <;> simp only [surplus, trans1] at htwo ⊢
        · exact hg0
        · exact absurd rfl (one_no hb)
        · exact hg0
        · have key : (b - (y - 1)) * D2 - ((b - (y - 1 + f)) * d1 + (b - (y - 1)) * d2)
              = (bh - b) * W := by
            have a : bh * W = (y - 1) * W + f * d1 := by rw [hbh]; field_simp
            have c : W = d1 + d2 - D2 := by rw [hW, hd1', hd2', hD2']; ring
            linear_combination (-1 : ℝ) * a - (b - (y - 1)) * c
          have : 0 < (bh - b) * W := mul_pos (by linarith) hW0
          exact absurd htwo (not_le.2 (by linarith))
      · rw [indicator_of_mem (by simpa using hb3)]
        cases c <;> simp only [trans1]
        · exact hd10.le
        · exact absurd rfl (one_no hb)
        · exact hd10.le
        · exact le_rfl
  refine lt_of_le_of_lt hbound ?_
  have hQ : 0 < (2 * y / 3 + θ) * (3 - y) := mul_pos (by linarith) (by linarith)
  have hbh0 : 0 ≤ bh := by linarith
  unfold mass
  rw [max_eq_right hbh0]
  rcases le_total (2 - bh) 0 with hc | hc
  · rw [max_eq_left hc]; simpa using hQ
  rw [max_eq_right hc]
  have e1 : (2 - bh) * d1 = ((3 - y) * W - f * d1) * d1 / W := by
    rw [hbh]; field_simp; ring
  rw [e1, div_lt_iff₀ hW0]
  have id : (2 * y / 3 + θ) * (3 - y) * W - ((3 - y) * W - f * d1) * d1
      = f ^ 3 * (25 / 9) + f ^ 2 * (10 / 3 * (2 * y / 3 + θ) - 10 / 9 * (3 - y)) := by
    rw [hd1', hW]; linear_combination (f / 9) * foc
  have : 0 < f ^ 2 * (10 / 3 * (2 * y / 3 + θ) - 10 / 9 * (3 - y)) :=
    mul_pos (pow_pos hf 2) (by linarith)
  have : 0 < f ^ 3 := pow_pos hf 3
  linarith

/- (E) f ≥ 19/20. -/
lemma caseE (h : Eqm y θ) (hq : y = 2 - q) (f : ℝ) (hf : 19 / 20 ≤ f) :
    Vhi μ0 (M0 θ q (q - f)) < (2 * y / 3 + θ) * (3 - y) := by
  obtain ⟨t0, t1, y0, y1, foc⟩ := h
  set D1 := Dg (q - f) + θ with hD1'
  set D2 := Dg q + θ with hD2'
  set d1 := dg (q - f) q + θ with hd1'
  set d2 := dg q (q - f) + θ with hd2'
  have hM : M0 θ q (q - f) = ⟨y - 1 + f, y - 1, D1, D2, d1, d2⟩ := by
    rw [M0_eq, show 1 - (q - f) = y - 1 + f by linarith, show 1 - q = y - 1 by linarith]
  have hD10 : 0 ≤ D1 := add_nonneg (Dg_nonneg _) t0
  have hd10 : 0 ≤ d1 := add_nonneg (dg_nonneg _ _) t0
  have hd20 : 0 ≤ d2 := add_nonneg (dg_nonneg _ _) t0
  have hd2D : d2 ≤ D2 := by
    have := dg_le_Dg q (q - f)
    rw [hd2', hD2']; linarith
  have hbound : Vhi μ0 (M0 θ q (q - f)) ≤ mass (y - 1 + f) * D1 := by
    have hle := Vhi_le (M0 θ q (q - f))
      (fun b => 0 + (Ioi (y - 1 + f)).indicator (fun _ => D1) b
        + (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b) (y - 1) (y - 1 + f) (y - 1)
      (integrable_step _ _ _ _ _) ?_
    · rw [integral_step] at hle
      refine hle.trans (le_of_eq ?_)
      ring
    intro b _ _ h1 h2 _
    have z : (Ioi (0:ℝ)).indicator (fun _ => (0:ℝ)) b = 0 := by simp [indicator_apply]
    rw [z, add_zero, zero_add, hM]
    have hg0 : 0 ≤ (Ioi (y - 1 + f)).indicator (fun _ => D1) b :=
      indicator_nonneg (fun _ _ => hD10) b
    refine ⟨hg0, fun c hc => ?_⟩
    have hn := hc .none
    have htwo := hc .two
    rcases lt_or_gt_of_ne h2 with hb | hb
    · have n1 : b - (y - 1 + f) < 0 := by linarith
      rw [indicator_of_notMem (by simpa using hb.le)]
      cases c <;> simp only [surplus, trans1] at hn htwo ⊢
      · exact le_rfl
      · rcases eq_or_lt_of_le hD10 with hz | hz
        · exact hz.ge
        exact absurd hn (not_le.2 (mul_neg_of_neg_of_pos n1 hz))
      · exact le_rfl
      · rcases eq_or_lt_of_le hd10 with hz | hz
        · exact hz.ge
        have a := mul_neg_of_neg_of_pos n1 hz
        rcases lt_or_gt_of_ne h1 with hb' | hb'
        · have a' : (b - (y - 1)) * d2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hd20
          exact absurd hn (not_le.2 (by linarith))
        · have a' : (b - (y - 1)) * d2 ≤ (b - (y - 1)) * D2 :=
            mul_le_mul_of_nonneg_left hd2D (by linarith)
          exact absurd htwo (not_le.2 (by linarith))
    · rw [indicator_of_mem (by simpa using hb)]
      have hd1D : d1 ≤ D1 := by
        have := dg_le_Dg (q - f) q
        rw [hd1', hD1']; linarith
      cases c <;> simp only [trans1]
      · exact hD10
      · exact le_rfl
      · exact hD10
      · exact hd1D
  refine lt_of_le_of_lt hbound ?_
  have hQ : 0 < (2 * y / 3 + θ) * (3 - y) := mul_pos (by linarith) (by linarith)
  have hs : 0 ≤ y - 1 + f := by linarith
  unfold mass
  rw [max_eq_right hs]
  rcases le_total (2 - (y - 1 + f)) 0 with hc | hc
  · rw [max_eq_left hc]; simpa using hQ
  rw [max_eq_right hc]
  have hD1le : D1 ≤ 16 * (y + f) / 15 + θ := by
    have := Dg_le (q - f)
    rw [show 2 - (q - f) = y + f by linarith, max_eq_right (by linarith)] at this
    rw [hD1']; linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hD1le hc) ?_
  have a : 0 ≤ f - 19 / 20 := by linarith
  have b : 0 ≤ 3 - y - f := by linarith
  nlinarith [mul_nonneg a b, mul_nonneg a a, mul_nonneg a t0,
    mul_nonneg a (by linarith : 0 ≤ y - 3 / 2),
    mul_nonneg t0 (by linarith : 0 ≤ 50 / 33 - y),
    mul_nonneg (by linarith : 0 ≤ y - 3 / 2) (by linarith : 0 ≤ 50 / 33 - y)]

/- Every other buyer price gives strictly less volume, under any tie breaking. -/
lemma best_reply (h : Eqm y θ) (hq : y = 2 - q) (r : ℝ) (hr : r ≠ q) :
    Vhi μ0 (M0 θ q r) < Vlo μ0 (M0 θ q q) := by
  rw [(volume_at h hq).1]
  have y0 := h.y0
  have y1 := h.y1
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have e : r = q - (q - r) := by ring
    rw [e]
    rcases lt_or_ge (q - r) (19 / 20) with h1 | h1
    · exact caseD h hq _ (by linarith) h1
    · exact caseE h hq _ h1
  · have e : r = q + (r - q) := by ring
    rw [e]
    rcases le_or_gt (r - q) (y - 1) with h1 | h1
    · exact caseA h hq _ (by linarith) h1
    rcases le_or_gt (r - q) (2 * y / 5) with h2 | h2
    · exact caseB h hq _ h1 h2
    · exact caseC h hq _ h2

end BestReply

/-! ## Theorems 2 and 3: the prices, and they are equilibria of the game -/

/- The solution of the first order condition, and the buyer price (the seller price is 1 - it). -/
def ystar (θ : ℝ) : ℝ := (12 - 27 * θ + 3 * Real.sqrt (16 + 88 * θ + 49 * θ ^ 2)) / 16

def qstar (θ : ℝ) : ℝ := 2 - ystar θ

lemma eqm_star {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 5 / 99) : Eqm (ystar θ) θ := by
  have hpos : 0 ≤ 16 + 88 * θ + 49 * θ ^ 2 := by positivity
  have hs := Real.sq_sqrt hpos
  have hs0 := Real.sqrt_nonneg (16 + 88 * θ + 49 * θ ^ 2)
  have lo : 4 + 9 * θ ≤ Real.sqrt (16 + 88 * θ + 49 * θ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 1 / 2 - θ)]
  have up : Real.sqrt (16 + 88 * θ + 49 * θ ^ 2) ≤ 404 / 99 + 9 * θ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 5 / 99 - θ) (by linarith : 0 ≤ 40 / 99 - θ)]
  unfold ystar
  refine ⟨h0, h1, by linarith, by linarith, ?_⟩
  linear_combination (9 / 32 : ℝ) * hs

lemma ystar_zero : ystar 0 = 3 / 2 := by
  have : Real.sqrt (16 + 88 * 0 + 49 * 0 ^ 2) = 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  unfold ystar; rw [this]; norm_num

lemma ystar_top : ystar (5 / 99) = 50 / 33 := by
  have : Real.sqrt (16 + 88 * (5 / 99) + 49 * (5 / 99) ^ 2) = 449 / 99 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  unfold ystar; rw [this]; norm_num

lemma qstar_zero : qstar 0 = 1 / 2 := by unfold qstar; rw [ystar_zero]; norm_num

lemma qstar_top : qstar (5 / 99) = 16 / 33 := by unfold qstar; rw [ystar_top]; norm_num

/-- Theorem 3. For every captive mass θ in [0, 5/99] the prices (qstar θ, 1 - qstar θ) are a
symmetric equilibrium of the game between the two associations. -/
theorem equilibrium_star (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 5 / 99) :
    Equilibrium ν0 μ0 1 θ (qstar θ) ∧
      ∀ r, r ≠ qstar θ →
        Vhi μ0 (market ν0 θ r (1 - r) (qstar θ) (1 - qstar θ))
          < Vlo μ0 (market ν0 θ (qstar θ) (1 - qstar θ) (qstar θ) (1 - qstar θ)) := by
  have h := eqm_star h0 h1
  have hq : ystar θ = 2 - qstar θ := by unfold qstar; ring
  have strict : ∀ r, r ≠ qstar θ → Vhi μ0 (M0 θ (qstar θ) r)
      < Vlo μ0 (M0 θ (qstar θ) (qstar θ)) := fun r hr => best_reply h hq r hr
  refine ⟨fun r => ?_, strict⟩
  show Vhi μ0 (M0 θ (qstar θ) r) ≤ Vlo μ0 (M0 θ (qstar θ) (qstar θ))
  by_cases hr : r = qstar θ
  · rw [hr, (volume_at h hq).1, (volume_at h hq).2]
  · exact (strict r hr).le

/-- Theorem 2. Without captive buyers pB = pS = 1/2; with captive mass 5/99 for each platform
pB = 16/33 and pS = 17/33. Both are equilibria. The buyer price falls, the seller price rises. -/
theorem example_prices :
    Equilibrium ν0 μ0 1 0 (1 / 2) ∧ Equilibrium ν0 μ0 1 (5 / 99) (16 / 33) ∧
      (1 : ℝ) - 1 / 2 = 1 / 2 ∧ (1 : ℝ) - 16 / 33 = 17 / 33 ∧
      (16 : ℝ) / 33 < 1 / 2 ∧ (1 : ℝ) / 2 < 17 / 33 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [← qstar_zero]; exact (equilibrium_star 0 le_rfl (by norm_num)).1
  · rw [← qstar_top]; exact (equilibrium_star _ (by norm_num) le_rfl).1

/- The table of the example: d, Dhat and sigma before and after. -/
theorem example_numbers :
    dB ν0 (1 / 2) (1 / 2) + 0 = 1 ∧ Dhat ν0 (1 / 2) + 0 = 8 / 5 ∧
      sig (dB ν0) (Dhat ν0) (1 / 2) 0 = 2 / 5 ∧
      dB ν0 (16 / 33) (16 / 33) + 5 / 99 = 35 / 33 ∧ Dhat ν0 (16 / 33) + 5 / 99 = 5 / 3 ∧
      sig (dB ν0) (Dhat ν0) (16 / 33) (5 / 99) = 3 / 7 := by
  have dg_eq : ∀ p : ℝ, -1 ≤ p → p < 2 → dg p p = min 2 (4 / 3 - 2 / 3 * p) ∧
      Dg p = 16 * (2 - p) / 15 := fun p h1 h2 => by
    have a : dg p p = min 2 (4 / 3 - 2 / 3 * p) := by
      unfold dg
      rw [show 4 / 3 - 2 / 3 * p = 2 * (2 - p) / 3 by ring, sub_self,
        min_eq_right (by linarith : (0:ℝ) ≤ 2 * (2 - p) / 5),
        min_eq_right (by norm_num : (0:ℝ) ≤ 2), zero_sub, max_neg_neg, neg_neg,
        max_eq_right (le_min (by norm_num) (by linarith))]
    have b : Dg p = 16 * (2 - p) / 15 := by
      unfold Dg
      rw [min_eq_right (by linarith : 2 * (2 - p) / 5 ≤ 2),
        max_eq_right (by linarith : (-2:ℝ) ≤ -(2 * (2 - p) / 3)),
        max_eq_right (by linarith : (0:ℝ) ≤ 2 * (2 - p) / 5 - -(2 * (2 - p) / 3))]
      ring
    exact ⟨a, b⟩
  have h1 := dg_eq (1 / 2) (by norm_num) (by norm_num)
  have h2 := dg_eq (16 / 33) (by norm_num) (by norm_num)
  unfold sig
  simp only [dB_ν0, Dhat_ν0, h1.1, h1.2, h2.1, h2.2]
  norm_num

/-- The buyer price is below 1/2 for every captive mass in (0, 5/99]. -/
theorem qstar_lt (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 5 / 99) : qstar θ < qstar 0 := by
  have : 4 + 9 * θ < Real.sqrt (16 + 88 * θ + 49 * θ ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [mul_pos h0 (by linarith : 0 < 1 / 2 - θ)]
  rw [qstar_zero]; unfold qstar ystar; linarith

lemma differentiableAt_qstar (θ : ℝ) (h0 : 0 ≤ θ) : DifferentiableAt ℝ qstar θ := by
  have : (16 + 88 * θ + 49 * θ ^ 2) ≠ 0 := by positivity
  unfold qstar ystar
  have h : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (16 + 88 * t + 49 * t ^ 2)) θ :=
    DifferentiableAt.sqrt (by fun_prop) this
  fun_prop

/-- dpB/dθ = -3/8 at θ = 0. -/
theorem hasDerivAt_qstar : HasDerivAt qstar (-3 / 8) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 16 + 88 * t + 49 * t ^ 2) 88 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul 88).const_add 16).add
      ((hasDerivAt_pow 2 (0:ℝ)).const_mul 49)
    exact this.congr_deriv (by norm_num)
  have h2 := h1.sqrt (by norm_num)
  have h3 := ((((hasDerivAt_id (0:ℝ)).const_mul 27).const_sub 12).add
    (h2.const_mul 3)).div_const 16 |>.const_sub 2
  have e : Real.sqrt (16 + 88 * 0 + 49 * 0 ^ 2) = 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  refine h3.congr_deriv ?_
  rw [e]; norm_num

/-! ## The regularity condition, footnote 37 and log concavity in the example -/

/- The expression of psi near the equilibrium. -/
def psiEx (p θ : ℝ) : ℝ :=
  (5 / 3) / (2 * (2 - p) / 3 + θ) * (2 - (16 * (2 - p) / 15 + θ) / (2 * (2 - p) / 3 + θ))
    - 1 / (1 + p)

lemma dg_diag {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : dg p p = 2 * (2 - p) / 3 := by
  have := dg_dear (q := p) (e := 0) (y := 2 - p) rfl (by linarith) le_rfl (by linarith)
  simpa using this

lemma hasDerivAt_dg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    HasDerivAt (fun r => dg r p) (-(5 / 3)) p := by
  have h : HasDerivAt (fun r : ℝ => p - r + 2 * (2 - r) / 3) (-(5 / 3)) p := by
    have := ((hasDerivAt_id p).const_sub p).add
      ((((hasDerivAt_id p).const_sub 2).const_mul 2).div_const 3)
    exact this.congr_deriv (by norm_num)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show p - 1 / 4 < p by linarith)
    (show p < p + 1 / 4 by linarith)] with r hr
  obtain ⟨a, b⟩ := hr
  unfold dg
  have c : min (2 * (2 - r) / 5) (p - r) = p - r := min_eq_right (by linarith)
  have c' : min 2 (p - r) = p - r := min_eq_right (by linarith)
  have d : max (-2) (-(2 * (2 - r) / 3)) = -(2 * (2 - r) / 3) := max_eq_right (by linarith)
  rw [c, c', d, max_eq_right (by linarith)]
  ring

lemma lam0_ex {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (θ : ℝ) :
    lam0 (dB ν0) p θ = (5 / 3) / (2 * (2 - p) / 3 + θ) := by
  have e : (fun r => dB ν0 r p + θ) = fun r => dg r p + θ := by
    funext r; rw [dB_ν0]
  unfold lam0
  rw [e, deriv_add_const, (hasDerivAt_dg h0 h1).deriv, neg_neg, dB_ν0, dg_diag h0 h1]

lemma sig_ex {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (θ : ℝ) :
    sig (dB ν0) (Dhat ν0) p θ
      = 2 - (16 * (2 - p) / 15 + θ) / (2 * (2 - p) / 3 + θ) := by
  unfold sig
  rw [Dhat_ν0, dB_ν0, dg_diag h0 h1, Dg_eq (by linarith) (by linarith)]

lemma lamS_ex {s : ℝ} (h0 : 0 < s) (h1 : s < 2) : lamS (DS μ0) s = 1 / (2 - s) := by
  have h : HasDerivAt (DS μ0) (-1) s := by
    refine ((hasDerivAt_id s).const_sub 2).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with r hr
    rw [DS_μ0, max_eq_right hr.1.le, max_eq_right (by linarith [hr.2])]
    rfl
  unfold lamS
  rw [h.deriv, neg_neg, DS_μ0, max_eq_right h0.le, max_eq_right (by linarith)]

lemma psi_ex {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (θ : ℝ) :
    psi (dB ν0) (Dhat ν0) (DS μ0) 1 p θ = psiEx p θ := by
  unfold psi psiEx
  rw [lam0_ex h0 h1, sig_ex h0 h1, lamS_ex (by linarith) (by linarith),
    show 2 - (1 - p) = 1 + p by ring]

/- psi vanishes where the first order condition holds. -/
lemma psiEx_zero (y θ : ℝ) (hd : 0 < 2 * y / 3 + θ) (hs : 0 < 3 - y)
    (foc : 8 * y ^ 2 + (27 * θ - 12) * y - 45 * θ + 9 * θ ^ 2 = 0) : psiEx (2 - y) θ = 0 := by
  unfold psiEx
  rw [show 2 - (2 - y) = y by ring, show 1 + (2 - y) = 3 - y by ring, sub_eq_zero]
  obtain ⟨d, hdd⟩ : ∃ d, d = 2 * y / 3 + θ := ⟨_, rfl⟩
  have k : d ^ 2 = 5 / 3 * (2 * d - (16 * y / 15 + θ)) * (3 - y) := by
    rw [hdd]; linear_combination (1 / 9 : ℝ) * foc
  have d0 : d ≠ 0 := by rw [hdd]; exact hd.ne'
  rw [← hdd]
  have e : 5 / 3 / d * (2 - (16 * y / 15 + θ) / d)
      = 5 / 3 * (2 * d - (16 * y / 15 + θ)) / d ^ 2 := by field_simp
  rw [e, div_eq_div_iff (pow_ne_zero 2 d0) hs.ne', one_mul, k]

lemma qstar_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 5 / 99) : 0 < qstar θ ∧ qstar θ < 1 := by
  have h := eqm_star h0 h1
  unfold qstar
  exact ⟨by linarith [h.y1], by linarith [h.y0]⟩

/- The equilibrium prices solve psi = 0. -/
theorem psi_star (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 5 / 99) :
    psi (dB ν0) (Dhat ν0) (DS μ0) 1 (qstar θ) θ = 0 := by
  obtain ⟨a, b⟩ := qstar_mem h0 h1
  have h := eqm_star h0 h1
  rw [psi_ex a b]
  have := h.y0
  have := h.y1
  exact psiEx_zero _ _ (by linarith [h.θ0]) (by linarith) h.foc

/- The regularity condition, WP p.43 (JEEA p.1023): "we postulate that dψ/dpB > 0". -/
theorem regularity (p θ : ℝ) (h0 : 0 < p) (h1 : p < 1) (hθ : 0 ≤ θ) :
    ∃ ψp, 0 < ψp ∧ HasDerivAt (fun x => psi (dB ν0) (Dhat ν0) (DS μ0) 1 x θ) ψp p := by
  set y := 2 - p with hy
  have hd : 0 < 2 * y / 3 + θ := by rw [hy]; linarith
  have hd' : HasDerivAt (fun x : ℝ => 2 * (2 - x) / 3 + θ) (-(2 / 3)) p := by
    have := ((((hasDerivAt_id p).const_sub 2).const_mul 2).div_const 3).add_const θ
    exact this.congr_deriv (by norm_num)
  have hD' : HasDerivAt (fun x : ℝ => 16 * (2 - x) / 15 + θ) (-(16 / 15)) p := by
    have := ((((hasDerivAt_id p).const_sub 2).const_mul 16).div_const 15).add_const θ
    exact this.congr_deriv (by norm_num)
  have hs : HasDerivAt (fun x : ℝ => 1 + x) 1 p := (hasDerivAt_id p).const_add 1
  have h := (((hasDerivAt_const p (5 / 3 : ℝ)).div hd' hd.ne').mul
    ((hD'.div hd' hd.ne').const_sub 2)).sub
    ((hasDerivAt_const p (1 : ℝ)).div hs (by linarith : (1:ℝ) + p ≠ 0))
  refine ⟨(8 * y / 45 + 16 * θ / 15) * (5 / 3) / (2 * y / 3 + θ) ^ 3 + 1 / (1 + p) ^ 2,
    ?_, ?_⟩
  · have a : 0 < 8 * y / 45 + 16 * θ / 15 := by rw [hy]; linarith
    have b : 0 < 1 + p := by linarith
    positivity
  · refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.div_apply]
      obtain ⟨d, hdd⟩ : ∃ d, d = 2 * y / 3 + θ := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, w = 1 + p := ⟨_, rfl⟩
      have d0 : d ≠ 0 := by rw [hdd]; exact hd.ne'
      have w0 : w ≠ 0 := by rw [hw]; linarith
      have y' : y = 3 * (d - θ) / 2 := by rw [hdd]; ring
      rw [← hy, ← hw, ← hdd, y']
      field_simp
      ring
    · filter_upwards [Ioo_mem_nhds h0 h1] with x hx
      rw [psi_ex hx.1 hx.2]
      rfl

/- Footnote 37 (WP p.43): "This regularity condition is satisfied when ∂λB0/∂pB and ∂σ/∂pB are
positive." Here ∂λ0/∂p > 0 always and ∂σ/∂p > 0 when θ > 0 (at θ = 0, σ = 2/5 is constant). -/
theorem footnote37 (p θ : ℝ) (h0 : 0 < p) (h1 : p < 1) (hθ : 0 ≤ θ) :
    (∃ a, 0 < a ∧ HasDerivAt (fun x => lam0 (dB ν0) x θ) a p) ∧
      ∃ s, 0 ≤ s ∧ (0 < θ → 0 < s) ∧ HasDerivAt (fun x => sig (dB ν0) (Dhat ν0) x θ) s p := by
  have hd : 0 < 2 * (2 - p) / 3 + θ := by linarith
  have hd' : HasDerivAt (fun x : ℝ => 2 * (2 - x) / 3 + θ) (-(2 / 3)) p := by
    have := ((((hasDerivAt_id p).const_sub 2).const_mul 2).div_const 3).add_const θ
    exact this.congr_deriv (by norm_num)
  have hD' : HasDerivAt (fun x : ℝ => 16 * (2 - x) / 15 + θ) (-(16 / 15)) p := by
    have := ((((hasDerivAt_id p).const_sub 2).const_mul 16).div_const 15).add_const θ
    exact this.congr_deriv (by norm_num)
  constructor
  · refine ⟨(10 / 9) / (2 * (2 - p) / 3 + θ) ^ 2, by positivity, ?_⟩
    have h := (hasDerivAt_const p (5 / 3 : ℝ)).div hd' hd.ne'
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    rw [lam0_ex hx.1 hx.2]
    rfl
  · refine ⟨(2 * θ / 5) / (2 * (2 - p) / 3 + θ) ^ 2, by positivity,
      fun t => by positivity, ?_⟩
    have h := (hD'.div hd' hd.ne').const_sub 2
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    rw [sig_ex hx.1 hx.2]
    rfl

/- Theorem 1 applies to the example (its hypotheses are not empty). -/
theorem sign_in_example :
    deriv qstar 0 < 0 ∧ sig (dB ν0) (Dhat ν0) (qstar 0) 0 = 2 / 5 := by
  have hσ : sig (dB ν0) (Dhat ν0) (qstar 0) 0 = 2 / 5 := by
    rw [qstar_zero, sig_ex (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, hσ⟩
  have hq0 : qstar 0 = 1 / 2 := qstar_zero
  have hq : HasDerivAt qstar (deriv qstar 0) 0 := (differentiableAt_qstar 0 le_rfl).hasDerivAt
  obtain ⟨ψp, hψp, hp⟩ := regularity (qstar 0) 0 (by rw [hq0]; norm_num)
    (by rw [hq0]; norm_num) le_rfl
  have hsol : ∀ᶠ θ in 𝓝 (0:ℝ), psi (dB ν0) (Dhat ν0) (DS μ0) 1 (qstar θ) θ = 0 := by
    have c : ContinuousAt qstar 0 := hq.continuousAt
    have c1 : ∀ᶠ θ in 𝓝 (0:ℝ), qstar θ ∈ Ioo (0:ℝ) 1 :=
      c.eventually_mem (Ioo_mem_nhds (by rw [hq0]; norm_num) (by rw [hq0]; norm_num))
    have c2 : ∀ᶠ θ in 𝓝 (0:ℝ), θ ∈ Ioo (-1 / 20 : ℝ) (5 / 99) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [c1, c2] with θ h1 h2
    have hpos : 0 ≤ 16 + 88 * θ + 49 * θ ^ 2 := by nlinarith [h2.1, sq_nonneg θ]
    have hs := Real.sq_sqrt hpos
    have foc : 8 * ystar θ ^ 2 + (27 * θ - 12) * ystar θ - 45 * θ + 9 * θ ^ 2 = 0 := by
      unfold ystar; linear_combination (9 / 32 : ℝ) * hs
    have y0 : 1 < ystar θ := by
      have := h1.2; unfold qstar at this; linarith
    have y1 : ystar θ < 2 := by
      have := h1.1; unfold qstar at this; linarith
    rw [psi_ex h1.1 h1.2]
    exact psiEx_zero _ _ (by linarith [h2.1]) (by linarith) foc
  have hψ : DifferentiableAt ℝ
      (fun x : ℝ × ℝ => psi (dB ν0) (Dhat ν0) (DS μ0) 1 x.1 x.2) (qstar 0, 0) := by
    have h : DifferentiableAt ℝ (fun x : ℝ × ℝ => psiEx x.1 x.2) (qstar 0, 0) := by
      unfold psiEx
      rw [hq0]
      fun_prop (disch := norm_num)
    refine h.congr_of_eventuallyEq ?_
    have : ∀ᶠ x : ℝ × ℝ in 𝓝 (qstar 0, 0), x.1 ∈ Ioo (0:ℝ) 1 :=
      continuousAt_fst.eventually_mem
        (Ioo_mem_nhds (by rw [hq0]; norm_num) (by rw [hq0]; norm_num))
    filter_upwards [this] with x hx
    exact psi_ex hx.1 hx.2 _
  have hslope : deriv (fun r => dB ν0 r (qstar 0)) (qstar 0) < 0 := by
    have e : (fun r => dB ν0 r (qstar 0)) = fun r => dg r (qstar 0) := by
      funext r; rw [dB_ν0]
    rw [e, (hasDerivAt_dg (by rw [hq0]; norm_num) (by rw [hq0]; norm_num)).deriv]
    norm_num
  have hd0 : 0 < dB ν0 (qstar 0) (qstar 0) + 0 := by
    rw [dB_ν0, hq0, dg_diag (by norm_num) (by norm_num)]; norm_num
  exact (sign_price (dB ν0) (Dhat ν0) (DS μ0) 1 0 _ ψp qstar hd0 hslope hψ hp hψp hq
    hsol).2.1.2 (by rw [hσ]; norm_num)

/-! ### Log concavity -/

lemma concaveOn_log_comp {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f)
    (hpos : ∀ x ∈ s, 0 < f x) : ConcaveOn ℝ s fun x => Real.log (f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 (hpos x hx) (hpos y hy) ha hb hab
  have h2 := hf.2 hx hy ha hb hab
  refine h1.trans (Real.log_le_log ?_ h2)
  exact (convex_Ioi (0:ℝ)) (hpos x hx) (hpos y hy) ha hb hab

lemma strictConcaveOn_log_comp {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f)
    (hpos : ∀ x ∈ s, 0 < f x) (hinj : InjOn f s) :
    StrictConcaveOn ℝ s fun x => Real.log (f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h1 := strictConcaveOn_log_Ioi.2 (hpos x hx) (hpos y hy)
    (fun h => hxy (hinj hx hy h)) ha hb hab
  have h2 := hf.2 hx hy ha.le hb.le hab
  refine h1.trans_le (Real.log_le_log ?_ h2)
  exact (convex_Ioi (0:ℝ)) (hpos x hx) (hpos y hy) ha.le hb.le hab

lemma concaveOn_min_affine (s : Set ℝ) (hs : Convex ℝ s) (c m : ℝ) :
    ConcaveOn ℝ s fun p => min 2 (c - m * p) := by
  have h1 : ConcaveOn ℝ s fun _ : ℝ => (2:ℝ) := concaveOn_const 2 hs
  have h2 : ConcaveOn ℝ s fun p => c - m * p := by
    refine ⟨hs, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination c * hab
  exact h1.inf h2

/- The three demands on the prices where they are positive. -/
lemma Dg_Iio {p : ℝ} (hp : p < 2) :
    Dg p = min 2 (4 / 5 - 2 / 5 * p) + min 2 (4 / 3 - 2 / 3 * p) := by
  unfold Dg
  rw [show 4 / 5 - 2 / 5 * p = 2 * (2 - p) / 5 by ring,
    show 4 / 3 - 2 / 3 * p = 2 * (2 - p) / 3 by ring]
  have a : max (-2) (-(2 * (2 - p) / 3)) = -min 2 (2 * (2 - p) / 3) := by
    rw [max_neg_neg]
  rw [a, sub_neg_eq_add, max_eq_right]
  exact add_nonneg (le_min (by norm_num) (by linarith)) (le_min (by norm_num) (by linarith))

lemma dg_Iio {p : ℝ} (hp : p < 2) : dg p p = min 2 (4 / 3 - 2 / 3 * p) := by
  unfold dg
  rw [show 4 / 3 - 2 / 3 * p = 2 * (2 - p) / 3 by ring, sub_self]
  have c : min (2 * (2 - p) / 5) 0 = 0 := min_eq_right (by linarith)
  have c' : min (2:ℝ) 0 = 0 := min_eq_right (by norm_num)
  have a : max (-2) (-(2 * (2 - p) / 3)) = -min 2 (2 * (2 - p) / 3) := by
    rw [max_neg_neg]
  rw [c, c', a, zero_sub, neg_neg, max_eq_right]
  exact le_min (by norm_num) (by linarith)

lemma Dg_pos_iff (p : ℝ) : 0 < Dg p ↔ p < 2 := by
  constructor
  · intro h
    by_contra hp
    have := Dg_le p
    rw [max_eq_left (by linarith)] at this
    linarith
  · intro hp
    rw [Dg_Iio hp]
    exact add_pos (lt_min (by norm_num) (by linarith)) (lt_min (by norm_num) (by linarith))

lemma dg_pos_iff (p : ℝ) : 0 < dg p p ↔ p < 2 := by
  constructor
  · intro h
    by_contra hp
    have h1 := dg_le_Dg p p
    have h2 := Dg_le p
    rw [max_eq_left (by linarith)] at h2
    linarith
  · intro hp
    rw [dg_Iio hp]
    exact lt_min (by norm_num) (by linarith)

lemma concaveOn_Dg (θ : ℝ) : ConcaveOn ℝ (Iio 2) fun p => Dg p + θ := by
  have h := ((concaveOn_min_affine (Iio 2) (convex_Iio 2) (4 / 5) (2 / 5)).add
    (concaveOn_min_affine (Iio 2) (convex_Iio 2) (4 / 3) (2 / 3))).add
    (concaveOn_const θ (convex_Iio 2))
  refine h.congr fun p hp => ?_
  simp only [Pi.add_apply]
  rw [Dg_Iio hp]

lemma concaveOn_dg (θ : ℝ) : ConcaveOn ℝ (Iio 2) fun p => dg p p + θ := by
  have h := (concaveOn_min_affine (Iio 2) (convex_Iio 2) (4 / 3) (2 / 3)).add
    (concaveOn_const θ (convex_Iio 2))
  refine h.congr fun p hp => ?_
  simp only [Pi.add_apply]
  rw [dg_Iio hp]

lemma concaveOn_DSex : ConcaveOn ℝ (Iio 2) (DS μ0) := by
  have h : ConcaveOn ℝ (Iio 2) fun p : ℝ => min 2 (2 - 1 * p) :=
    concaveOn_min_affine (Iio 2) (convex_Iio 2) 2 1
  refine h.congr fun p hp => ?_
  have hp' : p < 2 := hp
  show min 2 (2 - 1 * p) = DS μ0 p
  rw [DS_μ0, one_mul]
  rcases le_total p 0 with h0 | h0
  · rw [max_eq_left h0, sub_zero, max_eq_right (by norm_num : (0:ℝ) ≤ 2),
      min_eq_left (by linarith)]
  · rw [max_eq_right h0, max_eq_right (by linarith), min_eq_right (by linarith)]

lemma DS_pos_iff (p : ℝ) : 0 < DS μ0 p ↔ p < 2 := by
  rw [DS_μ0, lt_max_iff, sub_pos, max_lt_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl 0)
    · exact h.2
  · exact fun h => Or.inr ⟨by norm_num, h⟩

/-! ## Theorem 4: Proposition 5(2), captive half, and its negation -/

/- Inequality (10) holds for every symmetric buyer distribution without ties. -/
lemma ineq10_of_noTies (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (hs : Symm ν)
    (ht : ∀ a c : ℝ, ν {b | b.1 - a = b.2 - c} = 0) (a c : ℝ) :
    dB ν a c ≤ Dhat ν a ∧ Dhat ν a ≤ dB ν a c + dB ν c a := by
  have m : MeasurableSet {b : ℝ × ℝ | max 0 (b.1 - a) < b.2 - c} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have swapped : ν.real {b : ℝ × ℝ | max 0 (b.1 - a) < b.2 - c} = dB ν c a := by
    have h := map_measureReal_apply (μ := ν) measurable_swap
      (measurableSet_lt (f := fun b : ℝ × ℝ => max 0 (b.2 - a))
        (g := fun b => b.1 - c) (by fun_prop) (by fun_prop))
    rw [show ν.map Prod.swap = ν from hs] at h
    unfold dB
    exact h.symm
  constructor
  · unfold dB Dhat
    refine measureReal_mono fun b hb => ?_
    have := (max_lt_iff.1 (show max 0 (b.2 - c) < b.1 - a from hb)).1
    exact (sub_pos.1 this : a < b.1)
  · rw [← swapped]
    have sub : {b : ℝ × ℝ | a < b.1} ⊆
        ({b | max 0 (b.2 - c) < b.1 - a} ∪ {b | max 0 (b.1 - a) < b.2 - c})
          ∪ {b | b.1 - a = b.2 - c} := by
      intro b hb
      have h1 : 0 < b.1 - a := sub_pos.2 hb
      rcases lt_trichotomy (b.2 - c) (b.1 - a) with h | h | h
      · exact Or.inl (Or.inl (max_lt h1 h))
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr (max_lt (h1.trans h) h))
    have z : ν.real {b : ℝ × ℝ | b.1 - a = b.2 - c} = 0 := by
      rw [measureReal_def, ht, ENNReal.toReal_zero]
    unfold Dhat dB
    calc ν.real {b : ℝ × ℝ | a < b.1}
        ≤ ν.real (({b | max 0 (b.2 - c) < b.1 - a} ∪ {b | max 0 (b.1 - a) < b.2 - c})
          ∪ {b | b.1 - a = b.2 - c}) := measureReal_mono sub
      _ ≤ ν.real ({b | max 0 (b.2 - c) < b.1 - a} ∪ {b | max 0 (b.1 - a) < b.2 - c})
          + ν.real {b | b.1 - a = b.2 - c} := measureReal_union_le _ _
      _ ≤ ν.real {b | max 0 (b.2 - c) < b.1 - a} + ν.real {b | max 0 (b.1 - a) < b.2 - c} := by
          rw [z, add_zero]; exact measureReal_union_le _ _

/- In the example the two surpluses differ by the location: ties have measure zero. -/
lemma noTies_ν0 (a c : ℝ) : ν0 {b | b.1 - a = b.2 - c} = 0 := by
  unfold ν0
  rw [Measure.map_apply measurable_v (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  refine measure_mono_null (t := {c - a}) (fun x hx => ?_) ?_
  · have h : v1 x - a = v2 x - c := hx
    have k : v2 x - v1 x = x := by unfold v1 v2; ring
    show x = c - a
    linarith
  · exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
      zero_le'


/- A demand is below its maximum at p: some other price gives more. -/
def Interior (D : ℝ → ℝ) : Set ℝ := {p | 0 < D p ∧ ∃ r, D p < D r}

/- The hypotheses of the captive half of Proposition 5(2), for captive masses θ in [0, θbar] and a
path q of equilibrium buyer prices; the seller price is P - q θ, P = c + m. -/
structure Admissible (ν : Measure (ℝ × ℝ)) (μ : Measure ℝ) (P θbar : ℝ) (q : ℝ → ℝ) : Prop where
  θbar_pos : 0 < θbar
  buyers : IsProbabilityMeasure ν
  sellers : IsProbabilityMeasure μ
  /- WP p.12: the surpluses "are drawn from continuous distributions" -/
  buyers_continuous : ∀ b, ν {b} = 0
  sellers_continuous : ∀ s, μ {s} = 0
  /- WP p.14: symmetric platforms -/
  symm : Symm ν
  /- WP p.13, (10): "dBi ≤ DBi ≤ dB1 + dB2" -/
  ineq10 : ∀ a b, dB ν a b ≤ Dhat ν a ∧ Dhat ν a ≤ dB ν a b + dB ν b a
  /- WP p.42: "DB and DS are (strictly) log concave" -/
  logconcave_Dhat : ∀ θ ∈ Icc 0 θbar,
    ConcaveOn ℝ {p | 0 < Dhat ν p} (fun p => Real.log (Dhat ν p + θ)) ∧
      StrictConcaveOn ℝ (Interior (Dhat ν)) (fun p => Real.log (Dhat ν p + θ))
  logconcave_dB : ∀ θ ∈ Icc 0 θbar,
    ConcaveOn ℝ {p | 0 < dB ν p p} (fun p => Real.log (dB ν p p + θ)) ∧
      StrictConcaveOn ℝ (Interior fun p => dB ν p p) (fun p => Real.log (dB ν p p + θ))
  logconcave_DS : ConcaveOn ℝ {s | 0 < DS μ s} (fun s => Real.log (DS μ s)) ∧
    StrictConcaveOn ℝ (Interior (DS μ)) (fun s => Real.log (DS μ s))
  /- WP p.21: symmetric equilibrium of the game between associations -/
  equilibrium : ∀ θ ∈ Icc 0 θbar, Equilibrium ν μ P θ (q θ)
  /- downward sloping demand, WP p.43: psi = 0 and the regularity condition -/
  slope : ∀ θ ∈ Icc 0 θbar, ∃ a < 0, HasDerivAt (fun r => dB ν r (q θ)) a (q θ)
  foc : ∀ θ ∈ Icc 0 θbar, psi (dB ν) (Dhat ν) (DS μ) P (q θ) θ = 0
  regular : ∀ θ ∈ Icc 0 θbar,
    ∃ ψp, 0 < ψp ∧ HasDerivAt (fun p => psi (dB ν) (Dhat ν) (DS μ) P p θ) ψp (q θ)
  differentiable : ∀ θ ∈ Icc 0 θbar, DifferentiableAt ℝ q θ

/- "The seller price ... decreases when there are captive buyers. The buyer price moves in the
opposite direction. (2) The same result holds under competition between associations, except that
the comparative statics with respect to captive buyers requires a regularity condition."
(JEEA p.1008), for small θ (JEEA p.1007). -/
def Prop52Captive : Prop :=
  ∀ (ν : Measure (ℝ × ℝ)) (μ : Measure ℝ) (P θbar : ℝ) (q : ℝ → ℝ), Admissible ν μ P θbar q →
    ∃ ε, 0 < ε ∧ ε ≤ θbar ∧ ∀ θ, 0 < θ → θ < ε → q 0 < q θ ∧ P - q θ < P - q 0

/-! ### The example with probability distributions

Divide the buyer density by 4 and the seller density by 2; captive mass θ becomes θ/4. No price
changes. -/

def ν1 : Measure (ℝ × ℝ) := (4 : ℝ≥0∞)⁻¹ • ν0

def μ1 : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • μ0

def q1 (θ : ℝ) : ℝ := qstar (4 * θ)

lemma noTies_ν1 (a c : ℝ) : ν1 {b | b.1 - a = b.2 - c} = 0 := by
  unfold ν1; rw [Measure.smul_apply, noTies_ν0, smul_zero]

lemma Dhat_ν1 (p : ℝ) : Dhat ν1 p = Dg p / 4 := by
  have h := Dhat_ν0 p
  unfold Dhat at h ⊢
  unfold ν1
  rw [measureReal_ennreal_smul_apply, h, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

lemma dB_ν1 (a b : ℝ) : dB ν1 a b = dg a b / 4 := by
  have h := dB_ν0 a b
  unfold dB at h ⊢
  unfold ν1
  rw [measureReal_ennreal_smul_apply, h, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

lemma DS_μ1 (s : ℝ) : DS μ1 s = DS μ0 s / 2 := by
  unfold DS μ1
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

def scale (k : ℝ) (M : Market) : Market :=
  ⟨M.s1, M.s2, k * M.D1, k * M.D2, k * M.d1, k * M.d2⟩

lemma optimal_scale {k : ℝ} (hk : 0 < k) (M : Market) (b : ℝ) (c : Choice) :
    Optimal (scale k M) b c ↔ Optimal M b c := by
  have h : ∀ c, surplus (scale k M) b c = k * surplus M b c := by
    intro c; cases c <;> simp only [surplus, scale] <;> ring
  unfold Optimal
  simp only [h, mul_le_mul_iff_right₀ hk]

lemma trans1_scale (k : ℝ) (M : Market) (c : Choice) :
    trans1 (scale k M) c = k * trans1 M c := by
  cases c <;> simp [trans1, scale]

lemma hi_scale {k : ℝ} (hk : 0 < k) (M : Market) (b : ℝ) : hi (scale k M) b = k * hi M b := by
  classical
  unfold hi
  refine Eq.trans ?_ (Finset.mul₀_sup' hk.le _ _ _).symm
  refine Finset.sup'_congr _ rfl fun c _ => ?_
  rw [mul_ite, mul_zero, trans1_scale]
  exact if_congr (optimal_scale hk M b c) rfl rfl

lemma lo_scale {k : ℝ} (hk : 0 < k) (M : Market) (b : ℝ) : lo (scale k M) b = k * lo M b := by
  classical
  unfold lo
  refine Eq.trans ?_ (Finset.apply_inf'_eq_inf'_comp _ (fun x => k * x)
    (fun x y => mul_min_of_nonneg x y hk.le)).symm
  refine Finset.inf'_congr _ rfl fun c _ => ?_
  rw [Function.comp_apply, mul_ite, trans1_scale, hi_scale hk]
  exact if_congr (optimal_scale hk M b c) rfl rfl

lemma market_ν1 (θ a b c d : ℝ) :
    market ν1 θ a b c d = scale (1 / 4) (market ν0 (4 * θ) a b c d) := by
  unfold market scale
  simp only [Dhat_ν1, dB_ν1, Dhat_ν0, dB_ν0, Market.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma equilibrium_scale {θ q : ℝ} (h : Equilibrium ν0 μ0 1 (4 * θ) q) :
    Equilibrium ν1 μ1 1 θ q := by
  intro r
  have hk : (0:ℝ) < 1 / 4 := by norm_num
  have e1 : ∀ M : Market, Vhi μ1 (scale (1 / 4) M) = 1 / 2 * (1 / 4 * Vhi μ0 M) := by
    intro M
    unfold Vhi μ1
    simp only [hi_scale hk]
    rw [integral_smul_measure, integral_const_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  have e2 : ∀ M : Market, Vlo μ1 (scale (1 / 4) M) = 1 / 2 * (1 / 4 * Vlo μ0 M) := by
    intro M
    unfold Vlo μ1
    simp only [lo_scale hk]
    rw [integral_smul_measure, integral_const_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  rw [market_ν1, market_ν1, e1, e2]
  have := h r
  linarith

lemma lam0_ν1 (p θ : ℝ) : lam0 (dB ν1) p θ = lam0 (dB ν0) p (4 * θ) := by
  have e1 : (fun r => dB ν1 r p + θ) = fun r => dg r p / 4 + θ := by funext r; rw [dB_ν1]
  have e0 : (fun r => dB ν0 r p + 4 * θ) = fun r => dg r p + 4 * θ := by funext r; rw [dB_ν0]
  unfold lam0
  rw [e1, e0, deriv_add_const, deriv_add_const, deriv_div_const, dB_ν1, dB_ν0,
    show dg p p / 4 + θ = (dg p p + 4 * θ) / 4 by ring, ← neg_div,
    div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]

lemma psi_ν1 (p θ : ℝ) :
    psi (dB ν1) (Dhat ν1) (DS μ1) 1 p θ = psi (dB ν0) (Dhat ν0) (DS μ0) 1 p (4 * θ) := by
  have h2 : sig (dB ν1) (Dhat ν1) p θ = sig (dB ν0) (Dhat ν0) p (4 * θ) := by
    unfold sig
    rw [Dhat_ν1, dB_ν1, Dhat_ν0, dB_ν0,
      show dg p p / 4 + θ = (dg p p + 4 * θ) / 4 by ring,
      show Dg p / 4 + θ = (Dg p + 4 * θ) / 4 by ring,
      div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]
  have h3 : ∀ s, lamS (DS μ1) s = lamS (DS μ0) s := by
    intro s
    have e : DS μ1 = fun s => DS μ0 s / 2 := funext DS_μ1
    unfold lamS
    rw [e, deriv_div_const, ← neg_div, div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  unfold psi
  rw [lam0_ν1, h2, h3]

lemma log_scaled {a θ : ℝ} (h : 0 < a + 4 * θ) :
    Real.log (a / 4 + θ) = Real.log (a + 4 * θ) - Real.log 4 := by
  rw [show a / 4 + θ = (a + 4 * θ) / 4 by ring, Real.log_div h.ne' (by norm_num)]

/- Log concavity of a quarter of a demand plus θ, from the unscaled demand. -/
lemma logconcave_quarter {f : ℝ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hf : ConcaveOn ℝ (Iio 2) fun p => f p + 4 * θ) (hpos : ∀ p, 0 < f p ↔ p < 2)
    (s : Set ℝ) (hs : Convex ℝ s) (h2 : s ⊆ Iio 2) :
    ConcaveOn ℝ s (fun p => Real.log (f p / 4 + θ)) ∧
      (InjOn f s → StrictConcaveOn ℝ s fun p => Real.log (f p / 4 + θ)) := by
  have hp : ∀ p ∈ s, 0 < f p + 4 * θ := fun p hp => by
    have := (hpos p).2 (h2 hp); linarith
  have e : EqOn (fun p => Real.log (f p + 4 * θ) - Real.log 4)
      (fun p => Real.log (f p / 4 + θ)) s := fun p h => (log_scaled (hp p h)).symm
  have c := hf.subset h2 hs
  constructor
  · exact ((concaveOn_log_comp c hp).sub (convexOn_const (Real.log 4) hs)).congr e
  · intro hinj
    have s1 := strictConcaveOn_log_comp c hp fun x hx y hy h => hinj hx hy (add_right_cancel h)
    have s2 : StrictConcaveOn ℝ s fun p => Real.log (f p + 4 * θ) - Real.log 4 := by
      refine ⟨s1.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have := s1.2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at this ⊢
      have l : a * Real.log 4 + b * Real.log 4 = Real.log 4 := by rw [← add_mul, hab, one_mul]
      linarith
    refine ⟨s2.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := s2.2 hx hy hxy ha hb hab
    have m := s2.1 hx hy ha.le hb.le hab
    rwa [e hx, e hy, e m] at this

lemma interior_Dhat : Interior (Dhat ν1) = Ioo (-3) 2 := by
  have key : ∀ r, Dg r ≤ 4 := fun r => by
    unfold Dg
    refine max_le (by norm_num) ?_
    linarith [min_le_left 2 (2 * (2 - r) / 5), le_max_left (-2) (-(2 * (2 - r) / 3))]
  have low : ∀ p, p ≤ -3 → Dg p = 4 := fun p hp => by
    rw [Dg_Iio (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]; norm_num
  ext p
  simp only [Interior, mem_ofPred_eq, mem_Ioo, Dhat_ν1]
  constructor
  · rintro ⟨h1, r, h2⟩
    have hp : p < 2 := (Dg_pos_iff p).1 (by linarith)
    refine ⟨?_, hp⟩
    by_contra h
    rw [low p (not_lt.1 h)] at h2
    linarith [key r]
  · rintro ⟨h1, h2⟩
    have := (Dg_pos_iff p).2 h2
    refine ⟨by linarith, -3, ?_⟩
    have : Dg p < 4 := by
      rw [Dg_Iio h2]
      have a : min 2 (4 / 5 - 2 / 5 * p) < 2 := min_lt_of_right_lt (by linarith)
      linarith [min_le_left 2 (4 / 3 - 2 / 3 * p)]
    rw [low (-3) le_rfl]; linarith

lemma interior_dB : (Interior fun p => dB ν1 p p) = Ioo (-1) 2 := by
  have key : ∀ r, dg r r ≤ 2 := fun r => by
    rcases lt_or_ge r 2 with h | h
    · rw [dg_Iio h]; exact min_le_left _ _
    · have : ¬ 0 < dg r r := fun c => absurd ((dg_pos_iff r).1 c) (not_lt.2 h)
      linarith [not_lt.1 this]
  have low : ∀ p, p ≤ -1 → dg p p = 2 := fun p hp => by
    rw [dg_Iio (by linarith), min_eq_left (by linarith)]
  ext p
  simp only [Interior, mem_ofPred_eq, mem_Ioo, dB_ν1]
  constructor
  · rintro ⟨h1, r, h2⟩
    have hp : p < 2 := (dg_pos_iff p).1 (by linarith)
    refine ⟨?_, hp⟩
    by_contra h
    rw [low p (not_lt.1 h)] at h2
    linarith [key r]
  · rintro ⟨h1, h2⟩
    have := (dg_pos_iff p).2 h2
    refine ⟨by linarith, -1, ?_⟩
    have : dg p p < 2 := by
      rw [dg_Iio h2]; exact min_lt_of_right_lt (by linarith)
    rw [low (-1) le_rfl]; linarith

lemma interior_DS : Interior (DS μ1) = Ioo 0 2 := by
  have key : ∀ r, DS μ0 r ≤ 2 := fun r => by
    rw [DS_μ0]
    exact max_le (by norm_num) (by linarith [le_max_left 0 r])
  have low : ∀ p, p ≤ 0 → DS μ0 p = 2 := fun p hp => by
    rw [DS_μ0, max_eq_left hp]; norm_num
  have mid : ∀ p, 0 < p → p < 2 → DS μ0 p = 2 - p := fun p h1 h2 => by
    rw [DS_μ0, max_eq_right h1.le, max_eq_right (by linarith)]
  ext p
  simp only [Interior, mem_ofPred_eq, mem_Ioo, DS_μ1]
  constructor
  · rintro ⟨h1, r, h2⟩
    have hp : p < 2 := (DS_pos_iff p).1 (by linarith)
    refine ⟨?_, hp⟩
    by_contra h
    rw [low p (not_lt.1 h)] at h2
    linarith [key r]
  · rintro ⟨h1, h2⟩
    rw [mid p h1 h2]
    refine ⟨by linarith, 0, ?_⟩
    rw [low 0 le_rfl]; linarith

theorem admissible_example : Admissible ν1 μ1 1 (5 / 396) q1 := by
  have hθ : ∀ θ ∈ Icc (0:ℝ) (5 / 396), 0 ≤ 4 * θ ∧ 4 * θ ≤ 5 / 99 := fun θ h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have prob : IsProbabilityMeasure ν1 := ⟨by
    have h : ν0 univ = 4 := by
      unfold ν0
      rw [Measure.map_apply measurable_v MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    unfold ν1
    rw [Measure.smul_apply, h, smul_eq_mul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have sym : Symm ν1 := by
    have h : ν0.map Prod.swap = ν0 := symm_ν0
    unfold Symm ν1
    rw [Measure.map_smul, h]
    exact measurable_swap.aemeasurable
  refine ⟨by norm_num, prob, ⟨?_⟩, ?_, ?_, sym, ineq10_of_noTies ν1 sym noTies_ν1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : μ0 univ = 2 := by
      unfold μ0
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    unfold μ1
    rw [Measure.smul_apply, h, smul_eq_mul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  · intro b
    refine measure_mono_null (t := {p | p.1 - 0 = p.2 - (b.2 - b.1)}) (fun p hp => ?_)
      (noTies_ν1 _ _)
    rw [mem_singleton_iff] at hp
    subst hp
    show p.1 - 0 = p.2 - (p.2 - p.1)
    ring
  · intro x
    unfold μ1 μ0
    rw [Measure.smul_apply, le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      Real.volume_singleton) zero_le', smul_zero]
  · intro θ h
    have c := concaveOn_Dg (4 * θ)
    have set : {p | 0 < Dhat ν1 p} = Iio 2 := by
      ext p
      simp only [mem_ofPred_eq, mem_Iio, Dhat_ν1, ← Dg_pos_iff]
      constructor <;> intro <;> linarith
    have e : (fun p => Real.log (Dhat ν1 p + θ)) = fun p => Real.log (Dg p / 4 + θ) := by
      funext p; rw [Dhat_ν1]
    rw [set, e, interior_Dhat]
    refine ⟨(logconcave_quarter h.1 c Dg_pos_iff _ (convex_Iio 2) subset_rfl).1,
      (logconcave_quarter h.1 c Dg_pos_iff _ (convex_Ioo _ _) Ioo_subset_Iio_self).2 ?_⟩
    refine StrictAntiOn.injOn fun x hx y hy hxy => ?_
    rw [Dg_Iio hx.2, Dg_Iio hy.2]
    have a : min 2 (4 / 5 - 2 / 5 * y) < min 2 (4 / 5 - 2 / 5 * x) := by
      rw [min_eq_right (by linarith [hy.1]), min_eq_right (by linarith [hx.1])]; linarith
    have b : min 2 (4 / 3 - 2 / 3 * y) ≤ min 2 (4 / 3 - 2 / 3 * x) :=
      min_le_min le_rfl (by linarith)
    linarith
  · intro θ h
    have c := concaveOn_dg (4 * θ)
    have set : {p | 0 < dB ν1 p p} = Iio 2 := by
      ext p
      simp only [mem_ofPred_eq, mem_Iio, dB_ν1, ← dg_pos_iff]
      constructor <;> intro <;> linarith
    have e : (fun p => Real.log (dB ν1 p p + θ)) = fun p => Real.log (dg p p / 4 + θ) := by
      funext p; rw [dB_ν1]
    rw [set, e, interior_dB]
    refine ⟨(logconcave_quarter h.1 c dg_pos_iff _ (convex_Iio 2) subset_rfl).1,
      (logconcave_quarter h.1 c dg_pos_iff _ (convex_Ioo _ _) Ioo_subset_Iio_self).2 ?_⟩
    refine StrictAntiOn.injOn fun x hx y hy hxy => ?_
    rw [dg_Iio hx.2, dg_Iio hy.2, min_eq_right (by linarith [hy.1]),
      min_eq_right (by linarith [hx.1])]
    linarith
  · have set : {s | 0 < DS μ1 s} = Iio 2 := by
      ext p
      simp only [mem_ofPred_eq, mem_Iio, DS_μ1, ← DS_pos_iff]
      constructor <;> intro <;> linarith
    have e : ∀ s, s < 2 → Real.log (DS μ0 s) - Real.log 2 = Real.log (DS μ1 s) := fun s hs => by
      rw [DS_μ1, Real.log_div ((DS_pos_iff s).2 hs).ne' (by norm_num)]
    rw [set, interior_DS]
    have pos : ∀ s ∈ Iio (2:ℝ), 0 < DS μ0 s := fun s hs => (DS_pos_iff s).2 hs
    constructor
    · exact ((concaveOn_log_comp concaveOn_DSex pos).sub (convexOn_const (Real.log 2) (convex_Iio 2))).congr
        fun s hs => e s hs
    · have s1 := strictConcaveOn_log_comp
        (concaveOn_DSex.subset (Ioo_subset_Iio_self (a := 0)) (convex_Ioo _ _))
        (fun s hs => pos s hs.2) (StrictAntiOn.injOn fun x hx y hy hxy => by
          rw [DS_μ0, DS_μ0, max_eq_right hx.1.le, max_eq_right hy.1.le,
            max_eq_right (by linarith [hx.2] : (0:ℝ) ≤ 2 - x),
            max_eq_right (by linarith [hy.2] : (0:ℝ) ≤ 2 - y)]
          linarith)
      refine ⟨s1.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
      have := s1.2 hx hy hxy ha hb hab
      have m := s1.1 hx hy ha.le hb.le hab
      simp only [smul_eq_mul] at this m ⊢
      rw [← e x hx.2, ← e y hy.2, ← e _ m.2]
      have l : a * Real.log 2 + b * Real.log 2 = Real.log 2 := by rw [← add_mul, hab, one_mul]
      linarith
  · intro θ h
    obtain ⟨a, b⟩ := hθ θ h
    exact equilibrium_scale (equilibrium_star _ a b).1
  · intro θ h
    obtain ⟨a, b⟩ := hθ θ h
    obtain ⟨c, d⟩ := qstar_mem a b
    refine ⟨-(5 / 3) / 4, by norm_num, ?_⟩
    have e : (fun r => dB ν1 r (q1 θ)) = fun r => dg r (q1 θ) / 4 := by funext r; rw [dB_ν1]
    rw [e]
    exact (hasDerivAt_dg c d).div_const 4
  · intro θ h
    obtain ⟨a, b⟩ := hθ θ h
    rw [psi_ν1]
    exact psi_star _ a b
  · intro θ h
    obtain ⟨a, b⟩ := hθ θ h
    obtain ⟨c, d⟩ := qstar_mem a b
    have e : (fun p => psi (dB ν1) (Dhat ν1) (DS μ1) 1 p θ)
        = fun p => psi (dB ν0) (Dhat ν0) (DS μ0) 1 p (4 * θ) := by funext p; rw [psi_ν1]
    rw [e]
    exact regularity _ _ c d a
  · intro θ h
    obtain ⟨a, _⟩ := hθ θ h
    exact (differentiableAt_qstar _ a).comp θ (by fun_prop)

/-- The counterexample: admissible data in which the buyer price falls and the seller price rises
for every captive mass in (0, θbar], with derivative -3/2 (per unit of probability mass). -/
theorem counterexample :
    ∃ (ν : Measure (ℝ × ℝ)) (μ : Measure ℝ) (P θbar : ℝ) (q : ℝ → ℝ),
      Admissible ν μ P θbar q ∧ HasDerivAt q (-3 / 2) 0 ∧
        ∀ θ, 0 < θ → θ ≤ θbar → q θ < q 0 ∧ P - q 0 < P - q θ := by
  refine ⟨ν1, μ1, 1, 5 / 396, q1, admissible_example, ?_, fun θ h0 h1 => ?_⟩
  · have h : HasDerivAt qstar (-3 / 8) (4 * 0) := by rw [mul_zero]; exact hasDerivAt_qstar
    have := h.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_mul 4)
    exact this.congr_deriv (by norm_num)
  · have h : q1 θ < q1 0 := by
      unfold q1
      rw [mul_zero]
      exact qstar_lt _ (by linarith) (by linarith)
    exact ⟨h, by linarith⟩

/-- Theorem 4. The captive half of Proposition 5(2) does not hold as stated. -/
theorem not_prop52_captive : ¬ Prop52Captive := by
  intro H
  obtain ⟨ν, μ, P, θbar, q, hA, _, h⟩ := counterexample
  obtain ⟨ε, e0, e1, hε⟩ := H ν μ P θbar q hA
  have a := (hε (ε / 2) (by linarith) (by linarith)).1
  have b := (h (ε / 2) (by linarith) (by linarith)).1
  linarith

end RT5

#print axioms RT5.hasDerivAt_psi_theta
#print axioms RT5.deriv_price
#print axioms RT5.sign_price
#print axioms RT5.printed_direction
#print axioms RT5.equilibrium_star
#print axioms RT5.example_prices
#print axioms RT5.example_numbers
#print axioms RT5.qstar_lt
#print axioms RT5.hasDerivAt_qstar
#print axioms RT5.psi_star
#print axioms RT5.regularity
#print axioms RT5.footnote37
#print axioms RT5.sign_in_example
#print axioms RT5.integrable_hi
#print axioms RT5.admissible_example
#print axioms RT5.counterexample
#print axioms RT5.not_prop52_captive
