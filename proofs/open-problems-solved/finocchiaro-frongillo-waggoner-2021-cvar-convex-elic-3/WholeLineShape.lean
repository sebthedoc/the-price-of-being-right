import Mathlib

/-!
# No loss of the shape `max (a u) (b u - y * h u)` elicits conditional value at risk
on the whole real line

`a`, `b` convex and `h` affine on a real vector space of any dimension, `ψ` an
arbitrary link. Distributions with at most two points are enough.
-/

namespace CVaRShape

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Rockafellar-Uryasev objective of the law `p δ_{y₁} + (1 - p) δ_{y₂}`.
Its least value is the conditional value at risk at level `α`. -/
noncomputable def ru (α p y₁ y₂ t : ℝ) : ℝ :=
  (p * max 0 (t - y₁) + (1 - p) * max 0 (t - y₂)) / α - t

/-- The loss. -/
def L (a b : E → ℝ) (h : E →ᵃ[ℝ] ℝ) (u : E) (y : ℝ) : ℝ := max (a u) (b u - y * h u)

/-- Expected loss under `p δ_{y₁} + (1 - p) δ_{y₂}`. -/
def EL (a b : E → ℝ) (h : E →ᵃ[ℝ] ℝ) (p y₁ y₂ : ℝ) (u : E) : ℝ :=
  p * L a b h u y₁ + (1 - p) * L a b h u y₂

/-- `u` minimises the expected loss. -/
def IsBest (a b : E → ℝ) (h : E →ᵃ[ℝ] ℝ) (p y₁ y₂ : ℝ) (u : E) : Prop :=
  ∀ v, EL a b h p y₁ y₂ u ≤ EL a b h p y₁ y₂ v

/-- The loss and link elicit conditional value at risk on all laws with at most two points. -/
def Elicits (α : ℝ) (a b : E → ℝ) (h : E →ᵃ[ℝ] ℝ) (ψ : E → ℝ) : Prop :=
  ∀ p y₁ y₂ : ℝ, 0 ≤ p → p ≤ 1 →
    (∃ u, IsBest a b h p y₁ y₂ u) ∧
    ∀ u, IsBest a b h p y₁ y₂ u → IsLeast (Set.range (ru α p y₁ y₂)) (ψ u)

/-- If the lower point `-r` has mass at least `α`, the value is `r`. -/
lemma ru_least {α p r y : ℝ} (hα : 0 < α) (hp : α ≤ p) (hp1 : p ≤ 1) (hy : -r ≤ y) :
    IsLeast (Set.range (ru α p (-r) y)) r := by
  constructor
  · refine ⟨-r, ?_⟩
    have h2 : max 0 (-r - y) = 0 := max_eq_left (by linarith)
    simp [ru, h2]
  · rintro _ ⟨t, rfl⟩
    unfold ru
    rw [le_sub_iff_add_le, le_div_iff₀ hα]
    have h1 : 0 ≤ (1 - p) * max 0 (t - y) := mul_nonneg (by linarith) (le_max_left _ _)
    rcases le_total t (-r) with ht | ht
    · have h2 : 0 ≤ p * max 0 (t - -r) := mul_nonneg (by linarith) (le_max_left _ _)
      nlinarith
    · rw [max_eq_right (by linarith : 0 ≤ t - -r)]
      nlinarith

/-- A law whose points are at least `-r` has value `r` only if it puts mass
at least `α` on `-r`. -/
lemma ru_only {α p y₁ y₂ r : ℝ} (hα : 0 < α)
    (h1 : -r ≤ y₁) (h2 : -r ≤ y₂) (hr : IsLeast (Set.range (ru α p y₁ y₂)) r) :
    (y₁ = -r ∧ α ≤ p) ∨ (y₂ = -r ∧ α ≤ 1 - p) ∨ (y₁ = -r ∧ y₂ = -r) := by
  -- the objective at a point slightly above `-r`
  have key : ∀ ε, 0 < ε → r ≤ ru α p y₁ y₂ (-r + ε) := fun ε hε => hr.2 ⟨_, rfl⟩
  by_cases e1 : y₁ = -r
  · by_cases e2 : y₂ = -r
    · exact Or.inr (Or.inr ⟨e1, e2⟩)
    · refine Or.inl ⟨e1, ?_⟩
      have hd : 0 < y₂ + r := by
        rcases eq_or_lt_of_le h2 with h | h
        · exact absurd h.symm e2
        · linarith
      have := key _ hd
      unfold ru at this
      rw [e1, max_eq_right (by linarith : 0 ≤ -r + (y₂ + r) - -r),
        max_eq_left (by linarith : -r + (y₂ + r) - y₂ ≤ 0),
        le_sub_iff_add_le, le_div_iff₀ hα] at this
      nlinarith
  · have hd1 : 0 < y₁ + r := by
      rcases eq_or_lt_of_le h1 with h | h
      · exact absurd h.symm e1
      · linarith
    by_cases e2 : y₂ = -r
    · refine Or.inr (Or.inl ⟨e2, ?_⟩)
      have := key _ hd1
      unfold ru at this
      rw [e2, max_eq_right (by linarith : 0 ≤ -r + (y₁ + r) - -r),
        max_eq_left (by linarith : -r + (y₁ + r) - y₁ ≤ 0),
        le_sub_iff_add_le, le_div_iff₀ hα] at this
      nlinarith
    · exfalso
      have hd2 : 0 < y₂ + r := by
        rcases eq_or_lt_of_le h2 with h | h
        · exact absurd h.symm e2
        · linarith
      have := key _ (lt_min hd1 hd2)
      unfold ru at this
      have m1 := min_le_left (y₁ + r) (y₂ + r)
      have m2 := min_le_right (y₁ + r) (y₂ + r)
      rw [max_eq_left (by linarith : -r + min (y₁ + r) (y₂ + r) - y₁ ≤ 0),
        max_eq_left (by linarith : -r + min (y₁ + r) (y₂ + r) - y₂ ≤ 0)] at this
      simp only [mul_zero, add_zero, zero_div, zero_sub] at this
      linarith [lt_min hd1 hd2]

/-- Multipliers at a minimiser of `p max(a, f) + (1 - p) max(a, g)`. -/
lemma multipliers {a f g : E → ℝ} (ha : ConvexOn ℝ Set.univ a) (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (u : E)
    (hu : ∀ v, p * max (a u) (f u) + (1 - p) * max (a u) (g u)
      ≤ p * max (a v) (f v) + (1 - p) * max (a v) (g v)) :
    ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧
      (l < 1 → f u ≤ a u) ∧ (0 < l → a u ≤ f u) ∧
      (m < 1 → g u ≤ a u) ∧ (0 < m → a u ≤ g u) ∧
      ∀ v, p * ((1 - l) * a u + l * f u) + (1 - p) * ((1 - m) * a u + m * g u)
        ≤ p * ((1 - l) * a v + l * f v) + (1 - p) * ((1 - m) * a v + m * g v) := by
  set V := p * max (a u) (f u) + (1 - p) * max (a u) (g u) with hV
  let G : ℝ × ℝ × ℝ → ℝ := fun w => p * max w.1 w.2.1 + (1 - p) * max w.1 w.2.2
  have hq : 0 < 1 - p := by linarith
  let B : Set (ℝ × ℝ × ℝ) := {w | G w < V}
  let A : Set (ℝ × ℝ × ℝ) := {w | ∃ v, a v ≤ w.1 ∧ f v ≤ w.2.1 ∧ g v ≤ w.2.2}
  have hBo : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  have hBc : Convex ℝ B := by
    intro x hx y hy s t hs ht hst
    have hG : G (s • x + t • y) ≤ s * G x + t * G y := by
      have key : ∀ c d c' d' : ℝ, max (s * c + t * d) (s * c' + t * d')
          ≤ s * max c c' + t * max d d' := fun c d c' d' =>
        max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht))
      have k1 := mul_le_mul_of_nonneg_left (key x.1 y.1 x.2.1 y.2.1) hp.le
      have k2 := mul_le_mul_of_nonneg_left (key x.1 y.1 x.2.2 y.2.2) hq.le
      simp only [G, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith
    have : s * G x + t * G y < V := by
      have := convex_Iio (𝕜 := ℝ) V (show G x ∈ Set.Iio V from hx) (show G y ∈ Set.Iio V from hy)
        hs ht hst
      simpa using this
    exact lt_of_le_of_lt hG this
  have hAc : Convex ℝ A := by
    rintro x ⟨v, v1, v2, v3⟩ y ⟨w, w1, w2, w3⟩ s t hs ht hst
    refine ⟨s • v + t • w, ?_, ?_, ?_⟩
    · refine (ha.2 trivial trivial hs ht hst).trans ?_
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      gcongr
    · refine (hf.2 trivial trivial hs ht hst).trans ?_
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      gcongr
    · refine (hg.2 trivial trivial hs ht hst).trans ?_
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      gcongr
  have hd : Disjoint B A := by
    rw [Set.disjoint_left]
    rintro w hw ⟨v, v1, v2, v3⟩
    have h1 : G (a v, f v, g v) ≤ G w :=
      add_le_add (mul_le_mul_of_nonneg_left (max_le_max v1 v2) hp.le)
        (mul_le_mul_of_nonneg_left (max_le_max v1 v3) hq.le)
    have h2 : V ≤ G (a v, f v, g v) := hu v
    exact absurd (show G w < V from hw) (not_lt.mpr (h2.trans h1))
  obtain ⟨φ, s, hφB, hφA⟩ := geometric_hahn_banach_open hBc hBo hAc hd
  set c0 := φ (1, 0, 0) with hc0
  set c1 := φ (0, 1, 0) with hc1
  set c2 := φ (0, 0, 1) with hc2
  have hφ : ∀ x y z : ℝ, φ (x, y, z) = c0 * x + c1 * y + c2 * z := by
    intro x y z
    have : ((x, y, z) : ℝ × ℝ × ℝ) = x • (1, 0, 0) + y • (0, 1, 0) + z • (0, 0, 1) := by simp
    rw [this, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, ← hc0, ← hc1, ← hc2]
    ring
  have hG : ∀ x y z t : ℝ, G (x + t, y + t, z + t) = G (x, y, z) + t := by
    intro x y z t
    simp only [G, max_add_add_right]
    ring
  -- every point below the level `V` lies below the hyperplane
  have hB : ∀ x y z : ℝ, G (x, y, z) < V → c0 * x + c1 * y + c2 * z < s := by
    intro x y z hw
    rw [← hφ]; exact hφB _ hw
  have hAu : s ≤ c0 * a u + c1 * f u + c2 * g u := by
    rw [← hφ]; exact hφA _ ⟨u, le_rfl, le_rfl, le_rfl⟩
  have hGu : G (a u, f u, g u) = V := rfl
  set S := c0 + c1 + c2 with hS
  -- the hyperplane is bounded on the directions in which `G` does not increase
  have low : ∀ x y z : ℝ, G (x, y, z) ≤ 0 → c0 * x + c1 * y + c2 * z ≤ 0 := by
    intro x y z h0
    by_contra hc
    push Not at hc
    set k := c0 * x + c1 * y + c2 * z with hk
    set R := s - S * (V - G (0, 0, 0) - 1) with hR
    set n := max 0 (R / k) with hn
    have hn0 : 0 ≤ n := le_max_left _ _
    have hGn : G (n * x, n * y, n * z) = n * G (x, y, z) := by
      simp only [G, ← mul_max_of_nonneg _ _ hn0]; ring
    have h00 : G (0, 0, 0) = 0 := by simp [G]
    have h1 := hB (n * x + (V - 1)) (n * y + (V - 1)) (n * z + (V - 1)) (by
      rw [hG, hGn]; linarith [mul_nonpos_of_nonneg_of_nonpos hn0 h0])
    have h2 : R / k ≤ n := le_max_right _ _
    rw [div_le_iff₀ hc, hR, h00] at h2
    have : c0 * (n * x + (V - 1)) + c1 * (n * y + (V - 1)) + c2 * (n * z + (V - 1))
        = n * k + S * (V - 1) := by rw [hk, hS]; ring
    rw [this] at h1
    have : S * (V - 0 - 1) = S * (V - 1) := by ring
    linarith
  have pos : ∀ x y z : ℝ, x ≤ 0 → y ≤ 0 → z ≤ 0 → c0 * x + c1 * y + c2 * z ≤ 0 := by
    intro x y z hx hy hz
    refine low x y z (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le ?_)
      (mul_nonpos_of_nonneg_of_nonpos hq.le ?_))
    · exact max_le hx hy
    · exact max_le hx hz
  have p0 : 0 ≤ c0 := by have := pos (-1) 0 0 (by norm_num) le_rfl le_rfl; linarith
  have p1 : 0 ≤ c1 := by have := pos 0 (-1) 0 le_rfl (by norm_num) le_rfl; linarith
  have p2 : 0 ≤ c2 := by have := pos 0 0 (-1) le_rfl le_rfl (by norm_num); linarith
  have hSpos : 0 < S := by
    rcases lt_or_eq_of_le (show 0 ≤ S by rw [hS]; positivity) with h | h
    · exact h
    exfalso
    have z0 : c0 = 0 := by linarith
    have z1 : c1 = 0 := by linarith
    have z2 : c2 = 0 := by linarith
    have h1 := hB (V - G (0, 0, 0) - 1) (V - G (0, 0, 0) - 1) (V - G (0, 0, 0) - 1) (by
      have := hG 0 0 0 (V - G (0, 0, 0) - 1)
      simp only [zero_add] at this
      rw [this]; linarith)
    rw [z0, z1, z2] at h1 hAu
    linarith
  -- the hyperplane is below `G`
  have hSV : S * V ≤ s := by
    by_contra hc
    push Not at hc
    set e := (S * V - s) / S with he
    have he0 : 0 < e := div_pos (by linarith) hSpos
    have h1 := hB (V - e) (V - e) (V - e) (by
      have : G (V - e, V - e, V - e) = V - e := by simp [G]; ring
      linarith)
    have h2 : S * e = S * V - s := by rw [he]; field_simp
    have h3 : c0 * (V - e) + c1 * (V - e) + c2 * (V - e) = S * V - S * e := by rw [hS]; ring
    linarith
  have below : ∀ x y z : ℝ, c0 * x + c1 * y + c2 * z ≤ S * G (x, y, z) := by
    intro x y z
    have h0 := low (x + -G (x, y, z)) (y + -G (x, y, z)) (z + -G (x, y, z)) (by rw [hG]; linarith)
    have : c0 * (x + -G (x, y, z)) + c1 * (y + -G (x, y, z)) + c2 * (z + -G (x, y, z))
        = c0 * x + c1 * y + c2 * z - S * G (x, y, z) := by rw [hS]; ring
    linarith
  have c1le : c1 ≤ S * p := by
    have := below 0 1 0
    norm_num [G] at this
    linarith
  have c2le : c2 ≤ S * (1 - p) := by
    have := below 0 0 1
    norm_num [G] at this
    linarith
  have hSp : 0 < S * p := mul_pos hSpos hp
  have hSq : 0 < S * (1 - p) := mul_pos hSpos hq
  set l := c1 / (S * p) with hl
  set m := c2 / (S * (1 - p)) with hm
  have e1 : c1 = S * p * l := by rw [hl]; field_simp
  have e2 : c2 = S * (1 - p) * m := by rw [hm]; field_simp
  have l0 : 0 ≤ l := div_nonneg p1 hSp.le
  have m0 : 0 ≤ m := div_nonneg p2 hSq.le
  have l1 : l ≤ 1 := (div_le_one hSp).mpr c1le
  have m1 : m ≤ 1 := (div_le_one hSq).mpr c2le
  have comb : ∀ x y z : ℝ, c0 * x + c1 * y + c2 * z
      = S * (p * ((1 - l) * x + l * y) + (1 - p) * ((1 - m) * x + m * z)) := by
    intro x y z
    have : c0 = S - c1 - c2 := by rw [hS]; ring
    rw [this, e1, e2]; ring
  have hval : V ≤ p * ((1 - l) * a u + l * f u) + (1 - p) * ((1 - m) * a u + m * g u) :=
    le_of_mul_le_mul_left (by rw [← comb]; exact hSV.trans hAu) hSpos
  -- each term is at most the corresponding maximum, hence equal to it
  have up : ∀ k x y : ℝ, 0 ≤ k → k ≤ 1 → (1 - k) * x + k * y ≤ max x y := by
    intro k x y k0 k1
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr k1),
      mul_le_mul_of_nonneg_left (le_max_right x y) k0]
  have u1 := up l (a u) (f u) l0 l1
  have u2 := up m (a u) (g u) m0 m1
  have q1 : (1 - l) * a u + l * f u = max (a u) (f u) := by
    refine le_antisymm u1 (le_of_mul_le_mul_left ?_ hp)
    have := mul_le_mul_of_nonneg_left u2 hq.le
    linarith
  have q2 : (1 - m) * a u + m * g u = max (a u) (g u) := by
    refine le_antisymm u2 (le_of_mul_le_mul_left ?_ hq)
    have := mul_le_mul_of_nonneg_left u1 hp.le
    linarith
  have act : ∀ k x y : ℝ, 0 ≤ k → k ≤ 1 → (1 - k) * x + k * y = max x y →
      (k < 1 → y ≤ x) ∧ (0 < k → x ≤ y) := by
    intro k x y k0 k1 e
    constructor
    · intro hk
      by_contra hc
      push Not at hc
      rw [max_eq_right hc.le] at e
      nlinarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hc)]
    · intro hk
      by_contra hc
      push Not at hc
      rw [max_eq_left hc.le] at e
      nlinarith [mul_pos hk (sub_pos.mpr hc)]
  obtain ⟨a1, a2⟩ := act l _ _ l0 l1 q1
  obtain ⟨a3, a4⟩ := act m _ _ m0 m1 q2
  refine ⟨l, m, l0, l1, m0, m1, a1, a2, a3, a4, fun v => ?_⟩
  have hv : s ≤ c0 * a v + c1 * f v + c2 * g v := by
    rw [← hφ]; exact hφA _ ⟨v, le_rfl, le_rfl, le_rfl⟩
  rw [q1, q2, ← hV]
  exact le_of_mul_le_mul_left (by rw [← comb]; exact hSV.trans hv) hSpos

variable {a b : E → ℝ} {h : E →ᵃ[ℝ] ℝ}

/-- A lower bound for the expected loss by any choice of the pieces. -/
lemma le_EL {p y₁ y₂ l m : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (m0 : 0 ≤ m) (m1 : m ≤ 1) (v : E) :
    p * ((1 - l) * a v + l * (b v - y₁ * h v))
      + (1 - p) * ((1 - m) * a v + m * (b v - y₂ * h v)) ≤ EL a b h p y₁ y₂ v := by
  have up : ∀ k x y : ℝ, 0 ≤ k → k ≤ 1 → (1 - k) * x + k * y ≤ max x y := by
    intro k x y k0 k1
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr k1),
      mul_le_mul_of_nonneg_left (le_max_right x y) k0]
  exact add_le_add (mul_le_mul_of_nonneg_left (up _ _ _ l0 l1) hp)
    (mul_le_mul_of_nonneg_left (up _ _ _ m0 m1) (sub_nonneg.mpr hp1))

/-- A minimiser of the combined pieces whose value is attained is a best report. -/
lemma best_of {p y₁ y₂ l m : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (m0 : 0 ≤ m) (m1 : m ≤ 1) (u : E) (Φ : E → ℝ)
    (hΦ : ∀ v, p * ((1 - l) * a v + l * (b v - y₁ * h v))
      + (1 - p) * ((1 - m) * a v + m * (b v - y₂ * h v)) = Φ v)
    (hmin : ∀ v, Φ u ≤ Φ v) (hu : EL a b h p y₁ y₂ u = Φ u) : IsBest a b h p y₁ y₂ u := by
  intro v
  rw [hu]
  exact (hmin v).trans ((hΦ v).symm.le.trans (le_EL hp hp1 l0 l1 m0 m1 v))

/-- For every value `r` there is a report which minimises
`(1 - α) a + α b + α r h`, has `h ≥ 0`, and has its kink between `-r` and `-r + 1`. -/
lemma structure_of {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : ConvexOn ℝ Set.univ a)
    (hb : ConvexOn ℝ Set.univ b) {ψ : E → ℝ} (H : Elicits α a b h ψ) (r : ℝ) :
    ∃ u, (∀ v, (1 - α) * a u + α * b u + α * r * h u ≤ (1 - α) * a v + α * b v + α * r * h v) ∧
      0 ≤ h u ∧ a u ≤ b u - (-r) * h u ∧ b u - (-r + 1) * h u ≤ a u ∧ ψ u = r := by
  have conv : ∀ y : ℝ, ConvexOn ℝ Set.univ (fun v => b v - y * h v) := by
    intro y
    refine ⟨convex_univ, fun x _ z _ s t hs ht hst => ?_⟩
    have h1 := hb.2 (Set.mem_univ x) (Set.mem_univ z) hs ht hst
    have h2 : h (s • x + t • z) = s * h x + t * h z := by
      simpa using Convex.combo_affine_apply (f := h) (x := x) (y := z) hst
    simp only [smul_eq_mul] at h1 ⊢
    rw [h2]; linarith
  obtain ⟨⟨u, hu⟩, hψ⟩ := H α (-r) (-r + 1) hα.le hα1.le
  have hr : ψ u = r := (hψ u hu).unique (ru_least hα le_rfl hα1.le (by linarith))
  obtain ⟨l, m, l0, l1, m0, m1, a1, a2, a3, a4, hmin⟩ :=
    multipliers ha (conv (-r)) (conv (-r + 1)) hα hα1 u hu
  -- the two points regrouped according to the multipliers
  set q := α * l + (1 - α) * m with hq
  have hq0 : 0 ≤ q := add_nonneg (mul_nonneg hα.le l0) (mul_nonneg (by linarith) m0)
  have hq1 : q ≤ 1 := by
    have := mul_le_mul_of_nonneg_left l1 hα.le
    have := mul_le_mul_of_nonneg_left m1 (sub_nonneg.mpr hα1.le)
    linarith
  have split : ∀ w z : ℝ, 0 ≤ w → 0 ≤ z → ∃ y, -r ≤ y ∧ (w + z) * y = w * (-r) + z * (-r + 1) ∧
      (w + z = 0 → y = -r + 1) := by
    intro w z hw hz
    by_cases h0 : w + z = 0
    · refine ⟨-r + 1, by linarith, ?_, fun _ => rfl⟩
      have : w = 0 := by linarith
      have : z = 0 := by linarith
      simp [*]
    · have hpos : 0 < w + z := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      refine ⟨-r + z / (w + z), ?_, ?_, fun h => absurd h h0⟩
      · have := div_nonneg hz hpos.le; linarith
      · field_simp; ring
  obtain ⟨y₁, y1ge, y1eq, y1z⟩ := split (α * l) ((1 - α) * m)
    (mul_nonneg hα.le l0) (mul_nonneg (by linarith) m0)
  obtain ⟨y₂, y2ge, y2eq, y2z⟩ := split (α * (1 - l)) ((1 - α) * (1 - m))
    (mul_nonneg hα.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hsum : α * (1 - l) + (1 - α) * (1 - m) = 1 - q := by rw [hq]; ring
  rw [hsum] at y2eq y2z
  rw [← hq] at y1eq y1z
  -- `u` stays best for the regrouped law
  let Φ : E → ℝ := fun v => α * ((1 - l) * a v + l * (b v - (-r) * h v))
    + (1 - α) * ((1 - m) * a v + m * (b v - (-r + 1) * h v))
  have hΦ : ∀ v, q * ((1 - (1:ℝ)) * a v + 1 * (b v - y₁ * h v))
      + (1 - q) * ((1 - (0:ℝ)) * a v + 0 * (b v - y₂ * h v)) = Φ v := by
    intro v
    have e : q * (y₁ * h v) = (α * l * (-r) + (1 - α) * m * (-r + 1)) * h v := by
      rw [← y1eq]; ring
    simp only [Φ]
    linear_combination (-1 : ℝ) * e + (b v - a v) * hq
  -- activity of the regrouped points
  have k1 : 0 ≤ q * (b u - a u - y₁ * h u) := by
    have e : q * (b u - a u - y₁ * h u)
        = α * (l * (b u - (-r) * h u - a u)) + (1 - α) * (m * (b u - (-r + 1) * h u - a u)) := by
      linear_combination (-h u) * y1eq + (b u - a u) * hq
    have n : ∀ k d : ℝ, 0 ≤ k → (0 < k → a u ≤ d) → 0 ≤ k * (d - a u) := by
      intro k d k0 hk
      rcases lt_or_eq_of_le k0 with h' | h'
      · exact mul_nonneg k0 (sub_nonneg.mpr (hk h'))
      · simp [← h']
    rw [e]
    exact add_nonneg (mul_nonneg hα.le (n l _ l0 a2)) (mul_nonneg (by linarith) (n m _ m0 a4))
  have k2 : (1 - q) * (b u - a u - y₂ * h u) ≤ 0 := by
    have e : (1 - q) * (b u - a u - y₂ * h u)
        = α * ((1 - l) * (b u - (-r) * h u - a u))
          + (1 - α) * ((1 - m) * (b u - (-r + 1) * h u - a u)) := by
      linear_combination (-h u) * y2eq + (b u - a u) * hq
    have n : ∀ k d : ℝ, k ≤ 1 → (k < 1 → d ≤ a u) → (1 - k) * (d - a u) ≤ 0 := by
      intro k d k1' hk
      rcases lt_or_eq_of_le k1' with h' | h'
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (hk h'))
      · simp [h']
    rw [e]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le (n l _ l1 a1))
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (n m _ m1 a3))
  have hEL : EL a b h q y₁ y₂ u = Φ u := by
    have t1 : q * L a b h u y₁ = q * (b u - y₁ * h u) := by
      rcases lt_or_eq_of_le hq0 with h' | h'
      · have := nonneg_of_mul_nonneg_right k1 h'
        rw [L, max_eq_right (by linarith)]
      · simp [← h']
    have t2 : (1 - q) * L a b h u y₂ = (1 - q) * a u := by
      rcases lt_or_eq_of_le (sub_nonneg.mpr hq1) with h' | h'
      · have : b u - a u - y₂ * h u ≤ 0 := by
          by_contra hc
          push Not at hc
          exact absurd k2 (not_le.mpr (mul_pos h' hc))
        rw [L, max_eq_left (by linarith)]
      · simp [← h']
    rw [EL, t1, t2, ← hΦ u]; ring
  have best' : IsBest a b h q y₁ y₂ u :=
    best_of hq0 hq1 zero_le_one le_rfl le_rfl zero_le_one u Φ hΦ hmin hEL
  have least' : IsLeast (Set.range (ru α q y₁ y₂)) r := hr ▸ (H q y₁ y₂ hq0 hq1).2 u best'
  -- the multipliers are `(1, 0)` or `(0, 1)`
  have cases : (l = 1 ∧ m = 0) ∨ (l = 0 ∧ m = 1) := by
    have zl := mul_nonneg hα.le l0
    have zm := mul_nonneg (sub_nonneg.mpr hα1.le) m0
    have zl' := mul_nonneg hα.le (sub_nonneg.mpr l1)
    have zm' := mul_nonneg (sub_nonneg.mpr hα1.le) (sub_nonneg.mpr m1)
    have h1a : (1 - α) ≠ 0 := by linarith
    rcases ru_only hα y1ge y2ge least' with ⟨e, hle⟩ | ⟨e, hle⟩ | ⟨e, e'⟩
    · left
      rw [e] at y1eq
      have : (1 - α) * m = 0 := by linear_combination (-1 : ℝ) * y1eq - (-r) * hq
      have m00 : m = 0 := (mul_eq_zero.mp this).resolve_left h1a
      rw [m00, mul_zero, add_zero] at hq
      have : α * 1 ≤ α * l := by rw [mul_one, ← hq]; exact hle
      exact ⟨le_antisymm l1 (le_of_mul_le_mul_left this hα), m00⟩
    · right
      rw [e] at y2eq
      have : (1 - α) * (1 - m) = 0 := by linear_combination (-1 : ℝ) * y2eq + (-r) * hq
      have m11 : m = 1 := by
        have := (mul_eq_zero.mp this).resolve_left h1a
        linarith
      have : α * l ≤ α * 0 := by rw [m11] at hq; linarith
      exact ⟨le_antisymm (le_of_mul_le_mul_left this hα) l0, m11⟩
    · exfalso
      rw [e] at y1eq
      rw [e'] at y2eq
      have z1 : (1 - α) * m = 0 := by linear_combination (-1 : ℝ) * y1eq - (-r) * hq
      have z2 : (1 - α) * (1 - m) = 0 := by linear_combination (-1 : ℝ) * y2eq + (-r) * hq
      have := (mul_eq_zero.mp z1).resolve_left h1a
      have := (mul_eq_zero.mp z2).resolve_left h1a
      linarith
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have d1 : a u ≤ b u - (-r) * h u := a2 one_pos
    have d2 : b u - (-r + 1) * h u ≤ a u := a3 one_pos
    refine ⟨u, fun v => ?_, by linarith, d1, d2, hr⟩
    have := hmin v
    linear_combination this
  · exfalso
    have d1 : b u - (-r) * h u ≤ a u := a1 one_pos
    have d2 : a u ≤ b u - (-r + 1) * h u := a4 one_pos
    have hh : h u ≤ 0 := by linarith
    have best'' : IsBest a b h α (-r - 1) (-r + 1) u := by
      refine best_of hα.le hα1.le le_rfl zero_le_one zero_le_one le_rfl u _
        (fun v => rfl) (fun v => ?_) ?_
      · have := hmin v
        linear_combination this
      · rw [EL, L, L, max_eq_left (by linarith), max_eq_right d2]; ring
    have l'' : IsLeast (Set.range (ru α α (-r - 1) (-r + 1))) (r + 1) := by
      have := ru_least (r := r + 1) (y := -r + 1) hα (le_refl α) hα1.le (by linarith)
      rwa [show -(r + 1) = -r - 1 by ring] at this
    have := ((H α _ _ hα.le hα1.le).2 u best'').unique l''
    linarith

/-- **No loss of this shape elicits conditional value at risk on the whole line.** -/
theorem not_elicits {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : ConvexOn ℝ Set.univ a)
    (hb : ConvexOn ℝ Set.univ b) (ψ : E → ℝ) : ¬ Elicits α a b h ψ := by
  intro H
  obtain ⟨u0, min0, h0, d1, d2, ψ0⟩ := structure_of hα hα1 ha hb H 0
  by_cases hc : ∀ v, h v = h u0
  · -- `h` constant
    rcases lt_or_eq_of_le h0 with hk | hk
    · have best : IsBest a b h α (-1) 1 u0 := by
        refine best_of hα.le hα1.le zero_le_one le_rfl le_rfl zero_le_one u0 _
          (fun v => rfl) (fun v => ?_) ?_
        · have := min0 v
          rw [hc v]
          linear_combination this
        · have e1 : a u0 ≤ b u0 - (-1) * h u0 := by
            simp only [neg_zero] at d1; linarith
          have e2 : b u0 - 1 * h u0 ≤ a u0 := by simpa using d2
          rw [EL, L, L, max_eq_right e1, max_eq_left e2]; ring
      have l1 := ru_least (r := 1) (y := 1) hα (le_refl α) hα1.le (by norm_num)
      have := ((H α _ _ hα.le hα1.le).2 u0 best).unique l1
      linarith
    · have indep : ∀ v y y', L a b h v y = L a b h v y' := by
        intro v y y'
        simp [L, hc v, ← hk]
      have b0 : IsBest a b h α 0 (0 + 1) u0 := by
        refine best_of hα.le hα1.le zero_le_one le_rfl le_rfl zero_le_one u0 _
          (fun v => rfl) (fun v => ?_) ?_
        · have := min0 v
          linear_combination this
        · have e1 : a u0 ≤ b u0 - 0 * h u0 := by simpa using d1
          have e2 : b u0 - (0 + 1) * h u0 ≤ a u0 := by simpa using d2
          rw [EL, L, L, max_eq_right e1, max_eq_left e2]; ring
      have same : ∀ y y' : ℝ, IsBest a b h α y y' u0 := by
        intro y y' v
        have := b0 v
        unfold EL at this ⊢
        rw [indep u0 y 0, indep v y 0, indep u0 y' (0 + 1), indep v y' (0 + 1)]
        exact this
      have l : ∀ y : ℝ, IsLeast (Set.range (ru α α y y)) (-y) := by
        intro y
        have := ru_least (r := -y) (y := y) hα (le_refl α) hα1.le (by linarith)
        simpa using this
      have e1 := ((H α _ _ hα.le hα1.le).2 u0 (same 1 1)).unique (l 1)
      have e2 := ((H α _ _ hα.le hα1.le).2 u0 (same 2 2)).unique (l 2)
      linarith
  · -- `h` not constant: it takes the value `-1`
    push Not at hc
    obtain ⟨w, hw⟩ := hc
    have hne : h w - h u0 ≠ 0 := sub_ne_zero.mpr hw
    set t := (-1 - h u0) / (h w - h u0) with ht
    set v := AffineMap.lineMap u0 w t with hv
    have hhv : h v = -1 := by
      rw [hv, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', smul_eq_mul, ht]
      field_simp
      ring
    set R := ((1 - α) * a v + α * b v - ((1 - α) * a u0 + α * b u0)) / α + 1 with hR
    obtain ⟨u, minR, hR0, _, _, _⟩ := structure_of hα hα1 ha hb H R
    have h1 := minR v
    have h2 := min0 u
    rw [hhv] at h1
    have h3 : α * R = (1 - α) * a v + α * b v - ((1 - α) * a u0 + α * b u0) + α := by
      rw [hR]; field_simp
    have h4 : 0 ≤ α * R * h u := by
      have : 0 ≤ R := by
        have h5 := min0 v
        have : 0 ≤ (1 - α) * a v + α * b v - ((1 - α) * a u0 + α * b u0) := by
          simp only [mul_zero, zero_mul, add_zero] at h5; linarith
        rw [hR]; have := div_nonneg this hα.le; linarith
      exact mul_nonneg (mul_nonneg hα.le this) hR0
    simp only [mul_zero, zero_mul, add_zero] at h2
    linarith

end CVaRShape

#print axioms CVaRShape.not_elicits
