import Mathlib

/-! Counterexample at degree 4 to the separation of the weak 4-convex order
into a 3-convex shift followed by a 4-convex shift. -/

open MeasureTheory Set

namespace SepOrder

noncomputable def pp (n : ℕ) (x z : ℝ) : ℝ := (max (z - x) 0) ^ n

/-- `E (Z - x)_+ ^ n` -/
noncomputable def P (μ : Measure ℝ) (n : ℕ) (x : ℝ) : ℝ := ∫ z, pp n x z ∂μ

/-- `E Z^k` -/
noncomputable def M (μ : Measure ℝ) (k : ℕ) : ℝ := ∫ z, z ^ k ∂μ

/-! ### pointwise inequalities -/

lemma tangent3 (u h : ℝ) (hh : 0 ≤ h) :
    3 * h * (max (u - h) 0) ^ 2 ≤ (max u 0) ^ 3 - (max (u - h) 0) ^ 3 ∧
    (max u 0) ^ 3 - (max (u - h) 0) ^ 3 ≤ 3 * h * (max u 0) ^ 2 := by
  rcases le_total u 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith : u - h ≤ 0)]; simp
  rcases le_total (u - h) 0 with h2 | h2
  · rw [max_eq_left h1, max_eq_right h2]
    have huh : u ≤ h := by linarith
    refine ⟨?_, ?_⟩
    · have : 0 ≤ u ^ 3 := pow_nonneg h1 3
      nlinarith
    · nlinarith [mul_nonneg (mul_nonneg h1 h1) (by linarith : (0:ℝ) ≤ 3 * h - u)]
  · rw [max_eq_left h1, max_eq_left h2]
    have a : 0 ≤ h ^ 2 := sq_nonneg h
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg a (by linarith : (0:ℝ) ≤ 3 * u - 2 * h)]
    · nlinarith [mul_nonneg a (by linarith : (0:ℝ) ≤ 3 * u - h)]

lemma tangent2 (u h : ℝ) (hh : 0 ≤ h) :
    2 * h * (max (u - h) 0) ≤ (max u 0) ^ 2 - (max (u - h) 0) ^ 2 ∧
    (max u 0) ^ 2 - (max (u - h) 0) ^ 2 ≤ 2 * h * (max u 0) := by
  rcases le_total u 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith : u - h ≤ 0)]; simp
  rcases le_total (u - h) 0 with h2 | h2
  · rw [max_eq_left h1, max_eq_right h2]
    have huh : u ≤ h := by linarith
    refine ⟨by nlinarith [sq_nonneg u], by nlinarith [mul_nonneg h1 (by linarith : (0:ℝ) ≤ 2 * h - u)]⟩
  · rw [max_eq_left h1, max_eq_left h2]
    refine ⟨by nlinarith [sq_nonneg h], by nlinarith [sq_nonneg h]⟩

lemma lip1 (u h : ℝ) (hh : 0 ≤ h) :
    (max u 0) - (max (u - h) 0) ≤ h ∧ 0 ≤ (max u 0) - (max (u - h) 0) := by
  constructor
  · have : max u 0 ≤ max (u - h) 0 + h :=
      max_le (by linarith [le_max_left (u - h) 0]) (by linarith [le_max_right (u - h) 0])
    linarith
  · have : max (u - h) 0 ≤ max u 0 := max_le_max (by linarith) le_rfl
    linarith

/-! ### integrability -/

lemma integrable_pow (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : Integrable (fun z => |z| ^ 3) μ) (k : ℕ) (hk : k ≤ 3) :
    Integrable (fun z : ℝ => z ^ k) μ := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add h) (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  show |z| ^ k ≤ 1 + |z| ^ 3
  rcases le_total |z| 1 with h1 | h1
  · have := pow_le_one₀ (n := k) (abs_nonneg z) h1
    have := pow_nonneg (abs_nonneg z) 3
    linarith
  · have := pow_le_pow_right₀ h1 hk
    linarith

lemma integrable_pp (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : Integrable (fun z => |z| ^ 3) μ) (n : ℕ) (hn : n ≤ 3) (x : ℝ) :
    Integrable (pp n x) μ := by
  have hb : Integrable (fun z : ℝ => (2:ℝ) ^ n * ((1 + |x|) ^ n * (1 + |z| ^ 3))) μ :=
    (((integrable_const (1:ℝ)).add h).const_mul _).const_mul _
  refine Integrable.mono' hb (by unfold pp; fun_prop) (ae_of_all _ fun z => ?_)
  unfold pp
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (le_max_right _ _)]
  have hz := abs_nonneg z
  have hx := abs_nonneg x
  have h1 : max (z - x) 0 ≤ (1 + |x|) * (1 + |z|) := by
    apply max_le
    · nlinarith [le_abs_self z, neg_le_abs x, mul_nonneg hx hz]
    · positivity
  have h2 : (1 + |z|) ^ n ≤ 2 ^ n * (1 + |z| ^ 3) := by
    rcases le_total |z| 1 with c | c
    · calc (1 + |z|) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ ≤ 2 ^ n * (1 + |z| ^ 3) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hz 3])
    · calc (1 + |z|) ^ n ≤ (2 * |z|) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 2 ^ n * |z| ^ n := mul_pow _ _ _
        _ ≤ 2 ^ n * (1 + |z| ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [pow_le_pow_right₀ c hn]
  calc (max (z - x) 0) ^ n ≤ ((1 + |x|) * (1 + |z|)) ^ n :=
        pow_le_pow_left₀ (le_max_right _ _) h1 n
    _ = (1 + |x|) ^ n * (1 + |z|) ^ n := mul_pow _ _ _
    _ ≤ (1 + |x|) ^ n * (2 ^ n * (1 + |z| ^ 3)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! ### integrated inequalities -/

section
variable (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Integrable (fun z => |z| ^ 3) μ)
include hμ

lemma P3_bounds (a h : ℝ) (hh : 0 ≤ h) :
    3 * h * P μ 2 (a + h) ≤ P μ 3 a - P μ 3 (a + h) ∧
    P μ 3 a - P μ 3 (a + h) ≤ 3 * h * P μ 2 a := by
  have i3 := integrable_pp μ hμ 3 le_rfl
  have i2 := integrable_pp μ hμ 2 (by norm_num)
  unfold P
  rw [← integral_sub (i3 a) (i3 (a + h)), ← integral_const_mul, ← integral_const_mul]
  have e : ∀ z : ℝ, z - (a + h) = z - a - h := fun z => by ring
  constructor
  · refine integral_mono ((i2 _).const_mul _) ((i3 _).sub (i3 _)) fun z => ?_
    simp only [pp, e]; exact (tangent3 (z - a) h hh).1
  · refine integral_mono ((i3 _).sub (i3 _)) ((i2 _).const_mul _) fun z => ?_
    simp only [pp, e]; exact (tangent3 (z - a) h hh).2

lemma P2_bounds (a h : ℝ) (hh : 0 ≤ h) :
    2 * h * P μ 1 (a + h) ≤ P μ 2 a - P μ 2 (a + h) ∧
    P μ 2 a - P μ 2 (a + h) ≤ 2 * h * P μ 1 a := by
  have i2 := integrable_pp μ hμ 2 (by norm_num)
  have i1 := integrable_pp μ hμ 1 (by norm_num)
  unfold P
  rw [← integral_sub (i2 a) (i2 (a + h)), ← integral_const_mul, ← integral_const_mul]
  have e : ∀ z : ℝ, z - (a + h) = z - a - h := fun z => by ring
  constructor
  · refine integral_mono ((i1 _).const_mul _) ((i2 _).sub (i2 _)) fun z => ?_
    simp only [pp, e, pow_one]; exact (tangent2 (z - a) h hh).1
  · refine integral_mono ((i2 _).sub (i2 _)) ((i1 _).const_mul _) fun z => ?_
    simp only [pp, e, pow_one]; exact (tangent2 (z - a) h hh).2

lemma P1_lip (a h : ℝ) (hh : 0 ≤ h) :
    P μ 1 a - P μ 1 (a + h) ≤ h * μ.real univ ∧ 0 ≤ P μ 1 a - P μ 1 (a + h) := by
  have i1 := integrable_pp μ hμ 1 (by norm_num)
  unfold P
  rw [← integral_sub (i1 a) (i1 (a + h))]
  have e : ∀ z : ℝ, z - (a + h) = z - a - h := fun z => by ring
  constructor
  · have : ∫ z, (pp 1 a z - pp 1 (a + h) z) ∂μ ≤ ∫ _, h ∂μ := by
      refine integral_mono ((i1 _).sub (i1 _)) (integrable_const h) fun z => ?_
      simp only [pp, e, pow_one]; exact (lip1 (z - a) h hh).1
    simpa [mul_comm] using this
  · refine integral_nonneg fun z => ?_
    simp only [pp, e, pow_one, Pi.zero_apply]; exact (lip1 (z - a) h hh).2
end

lemma le_of_forall_small {a b C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → a ≤ b + C * t) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < C + 1 := by linarith
  have := h (ε / (C + 1)) (div_pos hε hp)
  have : C * (ε / (C + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hp]; nlinarith
  linarith

/-! ### the obstruction -/

/-- No law `μ` (the intermediate variable `Z`) can sit between a law `ν` (the variable `X`,
whose negative part is concentrated at `-1`) and a `Y` with `E Y³ = m > E X³` and
`E Y₊³ = E X₊³`. -/
theorem no_intermediate (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z => |z| ^ 3) μ) (hν : Integrable (fun z => |z| ^ 3) ν)
    (B : ℝ) (hsupp : ∀ᵐ x ∂ν, x ≤ B ∧ (x = -1 ∨ 0 ≤ x))
    (m1 : M μ 1 = M ν 1) (m2 : M μ 2 = M ν 2) (m3 : M ν 3 < M μ 3)
    (ord2 : ∀ x, 0 ≤ x → P ν 2 x ≤ P μ 2 x)
    (ord3 : P μ 3 0 ≤ P ν 3 0) : False := by
  -- G = P μ 3 - P ν 3 is nonincreasing on [0, ∞)
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P μ 3 b - P ν 3 b ≤ P μ 3 a - P ν 3 a := by
    intro a b ha hab
    have hC : 0 ≤ 3 * P ν 2 a * (b - a) := by
      have : 0 ≤ P ν 2 a := integral_nonneg fun z => by
        simp only [pp, Pi.zero_apply]; positivity
      have : 0 ≤ b - a := by linarith
      positivity
    have key : ∀ n : ℕ, 0 < n →
        P μ 3 b - P ν 3 b ≤ P μ 3 a - P ν 3 a + 3 * P ν 2 a * (b - a) * (1 / n) := by
      intro n hn
      set h := (b - a) / n with hh
      have h0 : 0 ≤ h := div_nonneg (by linarith) (Nat.cast_nonneg n)
      have step : ∀ k : ℕ,
          3 * h * (P ν 2 (a + (k + 1 : ℕ) * h) - P ν 2 (a + (k : ℕ) * h)) ≤
          (P μ 3 (a + (k : ℕ) * h) - P ν 3 (a + (k : ℕ) * h)) -
          (P μ 3 (a + (k + 1 : ℕ) * h) - P ν 3 (a + (k + 1 : ℕ) * h)) := by
        intro k
        have e : a + ((k + 1 : ℕ) : ℝ) * h = a + (k : ℝ) * h + h := by push_cast; ring
        rw [e]
        have c1 := (P3_bounds μ hμ (a + k * h) h h0).1
        have c2 := (P3_bounds ν hν (a + k * h) h h0).2
        have c3 := ord2 (a + k * h + h) (by positivity)
        have := mul_le_mul_of_nonneg_left c3 (by positivity : (0:ℝ) ≤ 3 * h)
        linarith
      have tot := Finset.sum_le_sum (s := Finset.range n) fun k _ => step k
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => P ν 2 (a + k * h)),
        Finset.sum_range_sub' (fun k : ℕ => P μ 3 (a + k * h) - P ν 3 (a + k * h))] at tot
      have en : a + (n : ℝ) * h = b := by
        rw [hh]; field_simp; ring
      simp only [en, Nat.cast_zero, zero_mul, add_zero] at tot
      have pos : 0 ≤ P ν 2 b := integral_nonneg fun z => by
        simp only [pp, Pi.zero_apply]; positivity
      have : 3 * P ν 2 a * (b - a) * (1 / n) = 3 * h * P ν 2 a := by rw [hh]; ring
      rw [this]
      nlinarith [mul_nonneg h0 pos]
    refine le_of_forall_small hC fun t ht => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    have := key (n + 1) (Nat.succ_pos n)
    push_cast at this
    have := mul_le_mul_of_nonneg_left hn.le hC
    linarith
  -- G ≥ 0
  have atB : P ν 3 B = 0 := by
    unfold P
    refine integral_eq_zero_of_ae (hsupp.mono fun x hx => ?_)
    simp [pp, max_eq_right (by linarith [hx.1] : x - B ≤ 0)]
  have G0 : ∀ a, 0 ≤ a → P μ 3 a = P ν 3 a := by
    intro a ha
    have up : P μ 3 a - P ν 3 a ≤ 0 := by
      have := mono 0 a le_rfl ha; linarith
    have low : 0 ≤ P μ 3 a - P ν 3 a := by
      have posB : 0 ≤ P μ 3 (max a B) := integral_nonneg fun z => by
        simp only [pp, Pi.zero_apply]; positivity
      have zB : P ν 3 (max a B) = 0 := by
        unfold P
        refine integral_eq_zero_of_ae (hsupp.mono fun x hx => ?_)
        simp [pp, max_eq_right (by linarith [hx.1, le_max_right a B] : x - max a B ≤ 0)]
      have := mono a (max a B) ha (le_max_left _ _)
      linarith
    linarith
  -- second order functions agree on [0, ∞)
  have nonneg1 : ∀ (κ : Measure ℝ) (x : ℝ), 0 ≤ P κ 1 x := fun κ x => integral_nonneg fun z => by
    simp [pp]
  have two : ∀ a h : ℝ, 0 ≤ a → 0 < h → P μ 2 (a + h) ≤ P ν 2 a ∧ P ν 2 (a + h) ≤ P μ 2 a := by
    intro a h ha hh
    have c1 := P3_bounds μ hμ a h hh.le
    have c2 := P3_bounds ν hν a h hh.le
    rw [G0 a ha, G0 (a + h) (by linarith)] at c1
    have h3 : 0 < 3 * h := by linarith
    exact ⟨le_of_mul_le_mul_left (c1.1.trans c2.2) h3,
      le_of_mul_le_mul_left (c2.1.trans c1.2) h3⟩
  have E2 : P μ 2 0 = P ν 2 0 := by
    refine le_antisymm ?_ (ord2 0 le_rfl)
    refine le_of_forall_small (C := 2 * P μ 1 0) (by linarith [nonneg1 μ 0]) fun t ht => ?_
    have := (two 0 t le_rfl ht).1
    have := (P2_bounds μ hμ 0 t ht.le).2
    linarith
  have E2' : ∀ h : ℝ, 0 < h → P μ 2 h = P ν 2 h := by
    intro h hh
    refine le_antisymm ?_ (ord2 h hh.le)
    refine le_of_forall_small (C := 2 * P ν 1 0) (by linarith [nonneg1 ν 0]) fun t ht => ?_
    set s := min t h with hs
    have s0 : 0 < s := lt_min ht hh
    have c := (two (h - s) s (by have := min_le_right t h; linarith) s0).1
    rw [sub_add_cancel] at c
    have d := (P2_bounds ν hν (h - s) s s0.le).2
    rw [sub_add_cancel] at d
    have mono1 : P ν 1 (h - s) ≤ P ν 1 0 := by
      have := (P1_lip ν hν 0 (h - s) (by have := min_le_right t h; linarith)).2
      rw [zero_add] at this; linarith
    have e1 := mul_le_mul_of_nonneg_left mono1 (by positivity : (0:ℝ) ≤ 2 * s)
    have e2 := mul_le_mul_of_nonneg_left (min_le_left t h) (by linarith [nonneg1 ν 0] : (0:ℝ) ≤ 2 * P ν 1 0)
    rw [← hs] at e2
    linarith
  have E1 : P μ 1 0 = P ν 1 0 := by
    have one : ∀ h : ℝ, 0 < h → P μ 1 h ≤ P ν 1 0 ∧ P ν 1 h ≤ P μ 1 0 := by
      intro h hh
      have c1 := P2_bounds μ hμ 0 h hh.le
      have c2 := P2_bounds ν hν 0 h hh.le
      rw [zero_add] at c1 c2
      rw [E2, E2' h hh] at c1
      have h2 : 0 < 2 * h := by linarith
      exact ⟨le_of_mul_le_mul_left (c1.1.trans c2.2) h2,
        le_of_mul_le_mul_left (c2.1.trans c1.2) h2⟩
    have l : ∀ (κ : Measure ℝ) [IsProbabilityMeasure κ], Integrable (fun z => |z| ^ 3) κ →
        ∀ t : ℝ, 0 < t → P κ 1 0 ≤ P κ 1 t + 1 * t := by
      intro κ _ hκ t ht
      have := (P1_lip κ hκ 0 t ht.le).1
      rw [zero_add, probReal_univ] at this
      linarith
    refine le_antisymm ?_ ?_
    · refine le_of_forall_small (C := 1) zero_le_one fun t ht => ?_
      linarith [l μ hμ t ht, (one t ht).1]
    · refine le_of_forall_small (C := 1) zero_le_one fun t ht => ?_
      linarith [l ν hν t ht, (one t ht).2]
  -- the negative part
  have expand : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], Integrable (fun z => |z| ^ 3) κ →
      ∫ z, (max (-z) 0) * (max (-z) 0 - 1) ^ 2 ∂κ =
        (P κ 3 0 - M κ 3) + 2 * (P κ 2 0 - M κ 2) + (P κ 1 0 - M κ 1) := by
    intro κ _ hκ
    have i3 := (integrable_pp κ hκ 3 le_rfl 0).sub (integrable_pow κ hκ 3 le_rfl)
    have i2 := ((integrable_pp κ hκ 2 (by norm_num) 0).sub
      (integrable_pow κ hκ 2 (by norm_num))).const_mul 2
    have i1 := (integrable_pp κ hκ 1 (by norm_num) 0).sub (integrable_pow κ hκ 1 (by norm_num))
    have s1 := integral_add (i3.add i2) i1
    have s2 := integral_add i3 i2
    have s3 := integral_const_mul (μ := κ) (2:ℝ) (fun z => pp 2 0 z - z ^ 2)
    have d3 := integral_sub (integrable_pp κ hκ 3 le_rfl 0) (integrable_pow κ hκ 3 le_rfl)
    have d2 := integral_sub (integrable_pp κ hκ 2 (by norm_num) 0)
      (integrable_pow κ hκ 2 (by norm_num))
    have d1 := integral_sub (integrable_pp κ hκ 1 (by norm_num) 0)
      (integrable_pow κ hκ 1 (by norm_num))
    simp only [Pi.add_apply, Pi.sub_apply] at s1 s2
    unfold P M
    rw [← d3, ← d2, ← d1, ← s3, ← s2, ← s1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [pp, sub_zero, pow_one]
    rcases le_total z 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -z)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : -z ≤ 0)]; ring
  have zν : ∫ z, (max (-z) 0) * (max (-z) 0 - 1) ^ 2 ∂ν = 0 := by
    refine integral_eq_zero_of_ae (hsupp.mono fun x hx => ?_)
    rcases hx.2 with h | h
    · subst h; norm_num
    · simp [max_eq_right (by linarith : -x ≤ 0)]
  have zμ : 0 ≤ ∫ z, (max (-z) 0) * (max (-z) 0 - 1) ^ 2 ∂μ :=
    integral_nonneg fun z => mul_nonneg (le_max_right _ _) (sq_nonneg _)
  rw [expand ν hν] at zν
  rw [expand μ hμ, G0 0 le_rfl, E2, E1, m1, m2] at zμ
  linarith

/-! ### finite laws -/

noncomputable def law {n : ℕ} (s w : Fin n → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (s i)

lemma integrable_law {n : ℕ} (s w : Fin n → ℝ) (f : ℝ → ℝ) : Integrable f (law s w) := by
  unfold law
  refine integrable_finsetSum_measure.2 fun i _ => ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_law {n : ℕ} (s w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ z, f z ∂(law s w) = ∑ i, w i * f (s i) := by
  unfold law
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · exact fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma prob_law {n : ℕ} (s w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    IsProbabilityMeasure (law s w) := by
  constructor
  simp only [law, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, h1, ENNReal.ofReal_one]

/-! ### the three-point example -/

noncomputable def sX : Fin 3 → ℝ := ![-1, 0, 2]
noncomputable def wX : Fin 3 → ℝ := ![3/22, 29/44, 9/44]
noncomputable def sY : Fin 3 → ℝ := ![-1/2, 1, 3]
noncomputable def wY : Fin 3 → ℝ := ![6/11, 9/22, 1/22]
noncomputable def X : Measure ℝ := law sX wX
noncomputable def Y : Measure ℝ := law sY wY

lemma hwX : ∀ i, 0 ≤ wX i := by intro i; fin_cases i <;> norm_num [wX]
lemma hwY : ∀ i, 0 ≤ wY i := by intro i; fin_cases i <;> norm_num [wY]
instance : IsProbabilityMeasure X :=
  prob_law _ _ hwX (by norm_num [wX, Fin.sum_univ_three])
instance : IsProbabilityMeasure Y :=
  prob_law _ _ hwY (by norm_num [wY, Fin.sum_univ_three])

lemma XP (n : ℕ) (x : ℝ) : P X n x =
    3/22 * (max (-1 - x) 0) ^ n + 29/44 * (max (0 - x) 0) ^ n + 9/44 * (max (2 - x) 0) ^ n := by
  rw [P, X, integral_law _ _ hwX]; simp [sX, wX, pp, Fin.sum_univ_three]

lemma YP (n : ℕ) (x : ℝ) : P Y n x =
    6/11 * (max (-1/2 - x) 0) ^ n + 9/22 * (max (1 - x) 0) ^ n + 1/22 * (max (3 - x) 0) ^ n := by
  rw [P, Y, integral_law _ _ hwY]; simp [sY, wY, pp, Fin.sum_univ_three]

lemma XM (k : ℕ) : M X k = 3/22 * (-1) ^ k + 29/44 * 0 ^ k + 9/44 * 2 ^ k := by
  rw [M, X, integral_law _ _ hwX]; simp [sX, wX, Fin.sum_univ_three]

lemma YM (k : ℕ) : M Y k = 6/11 * (-1/2) ^ k + 9/22 * 1 ^ k + 1/22 * 3 ^ k := by
  rw [M, Y, integral_law _ _ hwY]; simp [sY, wY, Fin.sum_univ_three]

/-- `X ≤ Y` in the weak 4-convex order. -/
theorem X_le_Y : M X 1 = M Y 1 ∧ M X 2 = M Y 2 ∧ ∀ x, P X 3 x ≤ P Y 3 x := by
  refine ⟨by rw [XM, YM]; norm_num, by rw [XM, YM]; norm_num, fun x => ?_⟩
  rw [XP, YP]
  rcases le_total x (-1) with h1 | h1
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ -1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 0 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 2 - x), max_eq_left (by linarith : (0:ℝ) ≤ -1/2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    nlinarith
  rw [max_eq_right (by linarith : -1 - x ≤ 0)]
  rcases le_total x (-1/2) with h2 | h2
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 0 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 2 - x), max_eq_left (by linarith : (0:ℝ) ≤ -1/2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    have e : (x + 1) ^ 3 ≤ (1/2) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith
  rw [max_eq_right (by linarith : -1/2 - x ≤ 0)]
  rcases le_total x 0 with h3 | h3
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 0 - x), max_eq_left (by linarith : (0:ℝ) ≤ 2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h3) (neg_nonneg.2 h3))
      (by linarith : (0:ℝ) ≤ x + 1/2), pow_nonneg (neg_nonneg.2 h3) 3]
  rw [max_eq_right (by linarith : 0 - x ≤ 0)]
  rcases le_total x 1 with h4 | h4
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    nlinarith [mul_nonneg (mul_nonneg h3 h3) (by linarith : (0:ℝ) ≤ 1 - x), pow_nonneg h3 3]
  rw [max_eq_right (by linarith : 1 - x ≤ 0)]
  rcases le_total x 2 with h5 | h5
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 2 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    have c : 0 ≤ (2 - x) := by linarith
    have d : (2 - x) ^ 3 * 8 ≤ (3 - x) ^ 3 := by
      have : (2 - x) * 2 ≤ 3 - x := by linarith
      have := pow_le_pow_left₀ (by linarith) this 3
      nlinarith
    nlinarith [pow_nonneg c 3]
  rw [max_eq_right (by linarith : 2 - x ≤ 0)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
  positivity

/-- There is no `Z` with `X ≤ Z` in the 3-convex order and `Z ≤ Y` in the 4-convex order. -/
theorem no_Z (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun z => |z| ^ 3) μ)
    (a1 : M μ 1 = M X 1) (a2 : M μ 2 = M X 2) (a : ∀ x, P X 2 x ≤ P μ 2 x)
    (b3 : M μ 3 = M Y 3) (b : ∀ x, P μ 3 x ≤ P Y 3 x) : False := by
  refine no_intermediate μ X hμ (integrable_law _ _ _) 2 ?_ a1 a2 ?_
    (fun x _ => a x) ?_
  · unfold X law
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro i
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    fin_cases i <;> norm_num [sX]
  · rw [b3, XM, YM]; norm_num
  · refine (b 0).trans_eq ?_
    rw [XP, YP]; norm_num

/-! ### the example with `Y` unbounded below -/

noncomputable def tq (k : ℕ) : ℝ := (1/2) ^ (k+1)

/-- geometric law on `-1, -2, -3, …` -/
noncomputable def tail : Measure ℝ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (tq k) • Measure.dirac (-((k:ℝ)+1))

lemma tq_pos (k : ℕ) : 0 < tq k := by unfold tq; positivity

lemma summ (j : ℕ) : Summable fun k : ℕ => tq k * ((k:ℝ)+1) ^ j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one j (r := (1/2:ℝ)) (by norm_num)
  have := (summable_nat_add_iff 1).2 h
  refine this.congr fun k => ?_
  unfold tq; push_cast; ring

lemma S0 : ∑' k, tq k = 1 := by
  have : (fun k => tq k) = fun k => (1/2) * (1/2:ℝ) ^ k := by
    funext k; unfold tq; rw [pow_succ']
  rw [this, tsum_mul_left, tsum_geometric_two]; norm_num

lemma shift (j : ℕ) : ∑' k, tq k * ((k:ℝ)+1) ^ j =
    1/2 + (1/2) * ∑' k, tq k * ((k:ℝ)+2) ^ j := by
  rw [(summ j).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · norm_num [tq]
  · refine tsum_congr fun k => ?_
    unfold tq; push_cast; ring

lemma summ0 : Summable tq := by simpa using summ 0

lemma S1 : ∑' k, tq k * ((k:ℝ)+1) ^ 1 = 2 := by
  have h := shift 1
  have e : ∑' k, tq k * ((k:ℝ)+2) ^ 1 = (∑' k, tq k * ((k:ℝ)+1) ^ 1) + ∑' k, tq k := by
    rw [← (summ 1).tsum_add summ0]
    exact tsum_congr fun k => by ring
  rw [e, S0] at h; linarith

lemma S2 : ∑' k, tq k * ((k:ℝ)+1) ^ 2 = 6 := by
  have h := shift 2
  have e : ∑' k, tq k * ((k:ℝ)+2) ^ 2 =
      (∑' k, tq k * ((k:ℝ)+1) ^ 2) + 2 * (∑' k, tq k * ((k:ℝ)+1) ^ 1) + ∑' k, tq k := by
    rw [← tsum_mul_left, ← (summ 2).tsum_add ((summ 1).mul_left 2),
      ← ((summ 2).add ((summ 1).mul_left 2)).tsum_add summ0]
    exact tsum_congr fun k => by ring
  rw [e, S1, S0] at h; linarith

lemma S3 : ∑' k, tq k * ((k:ℝ)+1) ^ 3 = 26 := by
  have h := shift 3
  have e : ∑' k, tq k * ((k:ℝ)+2) ^ 3 =
      (∑' k, tq k * ((k:ℝ)+1) ^ 3) + 3 * (∑' k, tq k * ((k:ℝ)+1) ^ 2)
      + 3 * (∑' k, tq k * ((k:ℝ)+1) ^ 1) + ∑' k, tq k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (summ 3).tsum_add ((summ 2).mul_left 3),
      ← ((summ 3).add ((summ 2).mul_left 3)).tsum_add ((summ 1).mul_left 3),
      ← (((summ 3).add ((summ 2).mul_left 3)).add ((summ 1).mul_left 3)).tsum_add summ0]
    exact tsum_congr fun k => by ring
  rw [e, S2, S1, S0] at h; linarith

lemma integrable_tail (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hb : ∀ k : ℕ, ‖f (-((k:ℝ)+1))‖ ≤ C * ((k:ℝ)+1) ^ 3) : Integrable f tail := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral tail
  rw [lintegral_sum_measure]
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0); simpa using this
  have key : ∀ k : ℕ,
      (∫⁻ a, ‖f a‖ₑ ∂(ENNReal.ofReal (tq k) • Measure.dirac (-((k:ℝ)+1))))
        ≤ ENNReal.ofReal (C * (tq k * ((k:ℝ)+1) ^ 3)) := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac' _ hf.eNorm, smul_eq_mul,
      ← ofReal_norm, ← ENNReal.ofReal_mul (tq_pos k).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (hb k) (tq_pos k).le
    linarith
  refine (_root_.tsum_le_tsum key).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg _ ((summ 3).mul_left C)]
  · exact ENNReal.ofReal_lt_top
  · intro k; have := (tq_pos k).le; positivity

lemma integral_tail (f : ℝ → ℝ) (hf : Integrable f tail) :
    ∫ z, f z ∂tail = ∑' k : ℕ, tq k * f (-((k:ℝ)+1)) := by
  unfold tail at *
  rw [integral_sum_measure hf]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (tq_pos k).le, smul_eq_mul]

noncomputable def sX' : Fin 3 → ℝ := ![-1, 0, 2]
noncomputable def wX' : Fin 3 → ℝ := ![1/8, 1423/2048, 369/2048]
noncomputable def sF : Fin 4 → ℝ := ![-1/2, 0, 1, 3]
noncomputable def wF : Fin 4 → ℝ := ![125/256, 227/2048, 369/1024, 41/1024]
noncomputable def X' : Measure ℝ := law sX' wX'
noncomputable def Y' : Measure ℝ := law sF wF + ENNReal.ofReal (1/2048) • tail

lemma hwX' : ∀ i, 0 ≤ wX' i := by intro i; fin_cases i <;> norm_num [wX']
lemma hwF : ∀ i, 0 ≤ wF i := by intro i; fin_cases i <;> norm_num [wF]
instance : IsProbabilityMeasure X' :=
  prob_law _ _ hwX' (by norm_num [wX', Fin.sum_univ_three])

instance : IsProbabilityMeasure Y' := by
  constructor
  have h1 : law sF wF univ = ENNReal.ofReal (2047/2048) := by
    simp only [law, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hwF i]
    congr 1; norm_num [wF, Fin.sum_univ_four]
  have h2 : tail univ = 1 := by
    simp only [tail, Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (tq_pos k).le) summ0, S0, ENNReal.ofReal_one]
  simp only [Y', _root_.add_apply, smul_apply, h1, h2, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma integral_Y' (f : ℝ → ℝ) (hf : Integrable f tail) :
    ∫ z, f z ∂Y' = (∑ i, wF i * f (sF i))
      + 1/2048 * ∑' k : ℕ, tq k * f (-((k:ℝ)+1)) := by
  rw [Y', integral_add_measure (integrable_law _ _ _) (hf.smul_measure ENNReal.ofReal_ne_top),
    integral_law _ _ hwF, integral_smul_measure, integral_tail f hf,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]

lemma int_tail_pow (j : ℕ) (hj : j ≤ 3) : Integrable (fun z : ℝ => z ^ j) tail := by
  refine integrable_tail _ (by fun_prop) 1 fun k => ?_
  have k1 : (1:ℝ) ≤ (k:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg (by linarith), one_mul]
  exact pow_le_pow_right₀ k1 hj

lemma int_tail_pp (x : ℝ) : Integrable (pp 3 x) tail := by
  refine integrable_tail _ (by unfold pp; fun_prop) ((|x|+1)^3) fun k => ?_
  have k0 := Nat.cast_nonneg (α := ℝ) k
  unfold pp
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (le_max_right _ _), ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 3
  nlinarith [neg_le_abs x, abs_nonneg x, mul_nonneg (abs_nonneg x) k0]

lemma X'P (n : ℕ) (x : ℝ) : P X' n x = 1/8 * (max (-1 - x) 0) ^ n
    + 1423/2048 * (max (0 - x) 0) ^ n + 369/2048 * (max (2 - x) 0) ^ n := by
  rw [P, X', integral_law _ _ hwX']; simp [sX', wX', pp, Fin.sum_univ_three]

lemma X'M (k : ℕ) : M X' k = 1/8 * (-1) ^ k + 1423/2048 * 0 ^ k + 369/2048 * 2 ^ k := by
  rw [M, X', integral_law _ _ hwX']; simp [sX', wX', Fin.sum_univ_three]

lemma Y'M (j : ℕ) (hj : j ≤ 3) : M Y' j =
    125/256 * (-1/2) ^ j + 227/2048 * 0 ^ j + 369/1024 * 1 ^ j + 41/1024 * 3 ^ j
      + 1/2048 * ((-1) ^ j * ∑' k : ℕ, tq k * ((k:ℝ)+1) ^ j) := by
  rw [M, integral_Y' _ (int_tail_pow j hj)]
  have e : ∑' k : ℕ, tq k * (-((k:ℝ)+1)) ^ j = (-1) ^ j * ∑' k : ℕ, tq k * ((k:ℝ)+1) ^ j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [neg_pow]; ring
  rw [e]
  simp [sF, wF, Fin.sum_univ_four]

lemma Y'P (x : ℝ) : P Y' 3 x =
    125/256 * (max (-1/2 - x) 0) ^ 3 + 227/2048 * (max (0 - x) 0) ^ 3
      + 369/1024 * (max (1 - x) 0) ^ 3 + 41/1024 * (max (3 - x) 0) ^ 3
      + 1/2048 * ∑' k : ℕ, tq k * pp 3 x (-((k:ℝ)+1)) := by
  rw [P, integral_Y' _ (int_tail_pp x)]
  congr 1
  simp [sF, wF, pp, Fin.sum_univ_four]

lemma tail_low (x : ℝ) : -26 - 3 * x * 6 - 3 * x ^ 2 * 2 - x ^ 3 ≤
    ∑' k : ℕ, tq k * pp 3 x (-((k:ℝ)+1)) := by
  have hs : Summable fun k : ℕ => tq k * pp 3 x (-((k:ℝ)+1)) := by
    have h := int_tail_pp x
    have s : Summable fun k : ℕ => tq k * ((|x|+1)^3 * ((k:ℝ)+1)^3) := by
      refine ((summ 3).mul_left ((|x|+1)^3)).congr fun k => by ring
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) s
    · exact mul_nonneg (tq_pos k).le (pow_nonneg (le_max_right _ _) 3)
    · refine mul_le_mul_of_nonneg_left ?_ (tq_pos k).le
      have k0 := Nat.cast_nonneg (α := ℝ) k
      rw [← mul_pow]
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 3
      nlinarith [neg_le_abs x, abs_nonneg x, mul_nonneg (abs_nonneg x) k0]
  have s3 := (summ 3).mul_left (-1)
  have s2 := (summ 2).mul_left (-3 * x)
  have s1 := (summ 1).mul_left (-3 * x ^ 2)
  have s0 := summ0.mul_left (-x ^ 3)
  have e : ∑' k : ℕ, ((-1) * (tq k * ((k:ℝ)+1)^3) + (-3 * x) * (tq k * ((k:ℝ)+1)^2)
      + (-3 * x^2) * (tq k * ((k:ℝ)+1)^1) + (-x^3) * tq k)
      = -26 - 3 * x * 6 - 3 * x ^ 2 * 2 - x ^ 3 := by
    rw [((s3.add s2).add s1).tsum_add s0, (s3.add s2).tsum_add s1, s3.tsum_add s2,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, S0, S1, S2, S3]
    ring
  rw [← e]
  refine Summable.tsum_le_tsum (fun k => ?_) (((s3.add s2).add s1).add s0) hs
  have h : (-((k:ℝ)+1) - x) ^ 3 ≤ pp 3 x (-((k:ℝ)+1)) :=
    Odd.pow_le_pow (by decide : Odd 3) |>.2 (le_max_left _ _)
  have := mul_le_mul_of_nonneg_left h (tq_pos k).le
  refine le_trans (le_of_eq ?_) this
  ring

theorem X'_le_Y' : M X' 1 = M Y' 1 ∧ M X' 2 = M Y' 2 ∧ ∀ x, P X' 3 x ≤ P Y' 3 x := by
  refine ⟨by rw [X'M, Y'M 1 (by norm_num), S1]; norm_num,
    by rw [X'M, Y'M 2 (by norm_num), S2]; norm_num, fun x => ?_⟩
  rw [X'P, Y'P]
  have T0 : 0 ≤ ∑' k : ℕ, tq k * pp 3 x (-((k:ℝ)+1)) :=
    tsum_nonneg fun k => mul_nonneg (tq_pos k).le (pow_nonneg (le_max_right _ _) 3)
  rcases le_total x (-1) with h1 | h1
  · have T := tail_low x
    rw [max_eq_left (by linarith : (0:ℝ) ≤ -1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 0 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 2 - x), max_eq_left (by linarith : (0:ℝ) ≤ -1/2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    nlinarith
  rw [max_eq_right (by linarith : -1 - x ≤ 0)]
  rcases le_total x (-1/2) with h2 | h2
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 0 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 2 - x), max_eq_left (by linarith : (0:ℝ) ≤ -1/2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    have e : (x + 1) ^ 3 ≤ (1/2) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith
  rw [max_eq_right (by linarith : -1/2 - x ≤ 0)]
  rcases le_total x 0 with h3 | h3
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 0 - x), max_eq_left (by linarith : (0:ℝ) ≤ 2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h3) (neg_nonneg.2 h3))
      (by linarith : (0:ℝ) ≤ x + 1/2), pow_nonneg (neg_nonneg.2 h3) 3]
  rw [max_eq_right (by linarith : 0 - x ≤ 0)]
  rcases le_total x 1 with h4 | h4
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 2 - x),
      max_eq_left (by linarith : (0:ℝ) ≤ 1 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    nlinarith [mul_nonneg (mul_nonneg h3 h3) (by linarith : (0:ℝ) ≤ 1 - x), pow_nonneg h3 3]
  rw [max_eq_right (by linarith : 1 - x ≤ 0)]
  rcases le_total x 2 with h5 | h5
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 2 - x), max_eq_left (by linarith : (0:ℝ) ≤ 3 - x)]
    have c : 0 ≤ (2 - x) := by linarith
    have d : (2 - x) ^ 3 * 8 ≤ (3 - x) ^ 3 := by
      have : (2 - x) * 2 ≤ 3 - x := by linarith
      have := pow_le_pow_left₀ (by linarith) this 3
      nlinarith
    nlinarith [pow_nonneg c 3]
  rw [max_eq_right (by linarith : 2 - x ≤ 0)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
  positivity

/-- `Y'` is unbounded below. -/
theorem Y'_unbounded (t : ℝ) : 0 < Y' (Iio t) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  have h1 : 0 < tail (Iio t) := by
    refine lt_of_lt_of_le ?_ (Measure.le_sum (fun k : ℕ =>
      ENNReal.ofReal (tq k) • Measure.dirac (-((k:ℝ)+1))) n (Iio t))
    have : -((n:ℝ)+1) ∈ Iio t := by
      simp only [mem_Iio]; linarith
    rw [smul_apply, Measure.dirac_apply_of_mem this, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_pos.2 (tq_pos n)
  rw [Y', _root_.add_apply, smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) h1.ne') le_add_self

/-- **Disproof of the conjecture at degree 4.** `X' ≤ Y'` in the weak 4-convex order
(`X'_le_Y'`), `Y'` is unbounded below, and no `Z` lies between them. -/
theorem no_Z' (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun z => |z| ^ 3) μ)
    (a1 : M μ 1 = M X' 1) (a2 : M μ 2 = M X' 2) (a : ∀ x, P X' 2 x ≤ P μ 2 x)
    (b3 : M μ 3 = M Y' 3) (b : ∀ x, P μ 3 x ≤ P Y' 3 x) : False := by
  refine no_intermediate μ X' hμ (integrable_law _ _ _) 2 ?_ a1 a2 ?_ (fun x _ => a x) ?_
  · unfold X' law
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro i
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    fin_cases i <;> norm_num [sX']
  · rw [b3, X'M, Y'M 3 le_rfl, S3]; norm_num
  · refine (b 0).trans_eq ?_
    have T : ∑' k : ℕ, tq k * pp 3 0 (-((k:ℝ)+1)) = 0 := by
      refine (tsum_congr fun k => ?_).trans tsum_zero
      have k0 := Nat.cast_nonneg (α := ℝ) k
      simp [pp, max_eq_right (by linarith : -1 + -(k:ℝ) ≤ 0)]
    rw [X'P, Y'P, T]; norm_num

#print axioms X_le_Y
#print axioms no_Z
#print axioms X'_le_Y'
#print axioms Y'_unbounded
#print axioms no_Z'

end SepOrder
