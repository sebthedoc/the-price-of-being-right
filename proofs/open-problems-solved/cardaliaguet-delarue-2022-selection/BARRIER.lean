/- BARRIER.lean: the barrier argument Lemma 3 (eps = 0) and the pointwise bound `Exit.Path.barrier_bound`. -/
import PATH

set_option linter.all false
set_option maxHeartbeats 4000000

namespace Exit.Path

open Set Real Exit

/-- 14 on [0,1/24], linear to 2/7 on [1/24,1/18], 2/7 after -/
noncomputable def gS (x : ℝ) : ℝ := max (2/7) (min 14 (2/7 + (1/18 - x) * (14 - 2/7) / (1/72)))
/-- b(t) = B/(1+B t/2), B = 2/7 -/
noncomputable def bS (t : ℝ) : ℝ := (2/7)/(1 + (2/7)*t/2)
/-- the front Y(t) = y1 (ln 49 / ln(a(t)/b(t)))^(17/8), y1 = 1/18 + 1/1000, a = 14/(1+7t) -/
noncomputable def YS (t : ℝ) : ℝ :=
  (1/18 + 1/1000) * (Real.log 49 / Real.log ((14/(1+14*t/2)) / bS t)) ^ (17/8 : ℝ)

/-- comparison on a time interval -/
lemma lat_compT {gm : ℕ → ℝ} (gp : ∀ n, 0 < gm n) (u u' : ℕ → ℝ → ℝ) (N0 : ℕ) (T : ℝ)
    (ud : ∀ n ≤ N0, ∀ t, 0 ≤ t → HasDerivWithinAt (u n) (u' n t) (Ici 0) t)
    (sup : ∀ n ≤ N0, ∀ t ∈ Icc 0 T, -(u n t)^2/2 + n * u n t * (u (n-1) t - u n t) ≤ u' n t)
    (init : ∀ n ≤ N0, gm n ≤ u n 0) : ∀ n ≤ N0, ∀ t ∈ Icc 0 T, lv gm n t ≤ u n t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nN t tT
    have pred : n - 1 ≤ N0 := le_trans (Nat.sub_le _ _) nN
    set l := lv gm n with hl
    set c : ℝ → ℝ := fun s => ((n:ℝ)+1/2) * (u n (max s 0) + l (max s 0)) - n * u (n-1) (max s 0) with hc
    have lp := lv_props gp n
    have cont : ∀ k ≤ N0, Continuous fun s => u k (max s 0) := fun k kN => by
      have co : ContinuousOn (u k) (Ici 0) := fun s hs => (ud k kN s hs).continuousWithinAt
      exact co.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
    have cc : Continuous c :=
      (continuous_const.mul ((cont n nN).add (lp.1.comp (continuous_id.max continuous_const)))).sub
        (continuous_const.mul (cont (n-1) pred))
    set f : ℝ → ℝ := fun s => u n s - l s with hf
    set f' : ℝ → ℝ := fun s => u' n s - (n * lv gm (n-1) s * l s - ((n:ℝ)+1/2) * (l s)^2) with hf'
    have fd : ∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici 0) s := fun s s0 =>
      (ud n nN s s0).sub (lp.2.2.2 s s0)
    have key : ∀ s ∈ Icc 0 T, -(c s) * f s ≤ f' s := by
      intro s sT
      have s0 := sT.1
      have m : max s 0 = s := max_eq_left s0
      have h1 := sup n nN s sT
      have h2 : (n:ℝ) * lv gm (n-1) s * l s ≤ n * u (n-1) s * l s := by
        rcases Nat.eq_zero_or_pos n with z | z
        · simp [z]
        · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) (lp.2.1 s).le
          exact ih (n-1) (by omega) pred s sT
      simp only [hc, m, hf, hf']
      nlinarith [h1, h2]
    set E : ℝ → ℝ := fun s => exp (∫ v in (0:ℝ)..s, c v) with hE
    have Ed : ∀ s, HasDerivAt E (E s * c s) s := fun s =>
      ((cc.integral_hasStrictDerivAt 0 s).hasDerivAt).exp
    have d : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => f s * E s) (f' s * E s + f s * (E s * c s)) (Ici 0) s :=
      fun s s0 => (fd s s0).mul (Ed s).hasDerivWithinAt
    have mono : MonotoneOn (fun s => f s * E s) (Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun s hs => ((d s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
        (f' := fun s => f' s * E s + f s * (E s * c s)) (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Icc] at hs ⊢
        exact (d s hs.1.le).mono (fun x hx => hx.1.le)
      · rw [interior_Icc] at hs
        have k := key s (Ioo_subset_Icc_self hs)
        have : 0 ≤ E s * (f' s + c s * f s) := mul_nonneg (exp_pos _).le (by linarith)
        nlinarith [this]
    have T0 : 0 ≤ T := le_trans tT.1 tT.2
    have le := mono ⟨le_rfl, T0⟩ tT tT.1
    have f0 : 0 ≤ f 0 := by
      have e : l 0 = gm n := lp.2.2.1
      have := init n nN
      simp only [hf, e]; linarith
    have E0 : E 0 = 1 := by simp [hE]
    have : 0 ≤ f t * E t := by
      have := mul_nonneg f0 (show 0 ≤ E 0 by rw [E0]; norm_num)
      exact this.trans le
    have := nonneg_of_mul_nonneg_left this (exp_pos _)
    simp only [hf] at this
    linarith

lemma gS_ge (x : ℝ) : 2/7 ≤ gS x := le_max_left _ _
lemma gS_le (x : ℝ) : gS x ≤ 14 := max_le (by norm_num) (min_le_left _ _)
lemma gS_anti : Antitone gS := fun x y h => by
  unfold gS
  refine max_le_max le_rfl (min_le_min le_rfl ?_)
  have : (1/18 - y) * (14 - 2/7) / (1/72) ≤ (1/18 - x) * (14 - 2/7) / (1/72 : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  linarith

lemma gS_right {x : ℝ} (h : 1/18 ≤ x) : gS x = 2/7 := by
  unfold gS
  refine max_eq_left (le_trans (min_le_right _ _) ?_)
  have : (1/18 - x) * (14 - 2/7) / (1/72 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)) (by norm_num)
  linarith

/-- **The pointwise bound** behind the front. -/
theorem barrier_bound (M : ℕ) (hM : 10000 ≤ M) (t : ℝ) (t0 : 0 ≤ t) (t3 : t ≤ 3) :
    (∀ n : ℕ, n ≤ M → YS t + 1/100 ≤ (n:ℝ)/M →
      lv (fun n : ℕ => gS ((n:ℝ)/M)) n t ≤ bS t + 1/1000) ∧
    (∀ n : ℕ, bS t ≤ lv (fun n : ℕ => gS ((n:ℝ)/M)) n t) := by
  have Mr : (10000:ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0:ℝ) < M := by linarith
  set gm : ℕ → ℝ := fun n : ℕ => gS ((n:ℝ)/M) with hgm
  have gp : ∀ n, 0 < gm n := fun n => lt_of_lt_of_le (by norm_num) (gS_ge _)
  have ga : ∀ n, gm (n+1) ≤ gm n := fun n => gS_anti (by gcongr; omega)
  refine ⟨?_, fun n => ?_⟩
  swap
  · have := lv_bot gp (antitone_nat_of_succ_le ga) (M := n) (v := 2/7) (by norm_num) (gS_ge _) t0
    exact this
  -- constants
  have B0 : (0:ℝ) < 2/7 := by norm_num
  have AB : (2/7:ℝ) < 14 := by norm_num
  set R : ℝ → ℝ := Rf 14 (2/7) with hR
  have ratio : ∀ s, 0 ≤ s → za 14 s / za (2/7) s = 7*(7+s)/(1+7*s) := fun s s0 => by
    unfold za
    have h1 : (1:ℝ)+7*s ≠ 0 := by positivity
    have h2 : (7:ℝ)+s ≠ 0 := by positivity
    have e1 : (1:ℝ)+14*s/2 = 1+7*s := by ring
    have e2 : (1:ℝ)+(2/7)*s/2 = (7+s)/7 := by ring
    rw [e1, e2]; field_simp; ring
  have R00 : R 0 = log 49 := by
    simp only [hR, Rf]; rw [ratio 0 le_rfl]; norm_num
  have L49 : (3:ℝ) ≤ log 49 := by
    rw [le_log_iff_exp_le (by norm_num)]
    have h := exp_one_lt_d9
    have e : exp 3 = (exp 1)^3 := by rw [← exp_nat_mul]; norm_num
    rw [e]
    have := pow_le_pow_left₀ (exp_pos 1).le h.le 3
    exact this.trans (by norm_num)
  have Rlo : ∀ s, 0 ≤ s → s ≤ 3 → 1 ≤ R s := fun s s0 s3 => by
    simp only [hR, Rf]
    rw [ratio s s0, le_log_iff_exp_le (div_pos (by linarith) (by linarith))]
    refine le_trans exp_one_lt_d9.le ?_
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have Rhi : ∀ s, 0 ≤ s → R s ≤ log 49 := fun s s0 => by
    simp only [hR, Rf]
    rw [ratio s s0]
    refine log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  set y1 : ℝ := 1/18 + 1/1000 with hy1
  set f0 : ℝ := M * y1 with hf0
  have f00 : 0 ≤ f0 := by rw [hf0, hy1]; positivity
  set c : ℝ → ℝ := cf 14 (2/7) f0 (1/8) with hc
  set f : ℝ → ℝ := ff 14 (2/7) f0 (1/8) with hf
  have fY : ∀ s, 0 ≤ s → f s = M * YS s := fun s s0 => by
    have e : log ((14/(1+14*s/2)) / bS s) = R s := by simp only [hR, Rf]; rfl
    simp only [hf, ff]
    rw [show Rf 14 (2/7) 0 = log 49 from R00, show (2:ℝ)+1/8 = 17/8 by norm_num]
    unfold YS; rw [e, hf0, hy1]; simp only [hR]; ring
  have cRf : ∀ s, 0 ≤ s → s ≤ 3 → c s = R s * f s ∧ f0 * log 49 ≤ c s := fun s s0 s3 => by
    have Rp : 0 < R s := lt_of_lt_of_le one_pos (Rlo s s0 s3)
    have q : 0 < log 49 / R s := div_pos (by linarith) Rp
    have one : 1 ≤ log 49 / R s := (one_le_div Rp).2 (Rhi s s0)
    have e0 : Rf 14 (2/7) 0 = log 49 := R00
    have e1 : Rf 14 (2/7) s = R s := rfl
    constructor
    · simp only [hc, hf, cf, ff, e0, e1]
      have zR : log 49 / R s * R s = log 49 := div_mul_cancel₀ _ Rp.ne'
      have e : (log 49 / R s) ^ ((2:ℝ)+1/8) = (log 49 / R s) ^ ((1:ℝ)+1/8) * (log 49 / R s) := by
        rw [← rpow_add_one q.ne']; congr 1; norm_num
      rw [e]
      linear_combination (-(f0 * (log 49 / R s) ^ ((1:ℝ)+1/8))) * zR
    · simp only [hc, cf, e0, e1]
      have := one_le_rpow one (by norm_num : (0:ℝ) ≤ 1+1/8)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg f00 (by linarith : (0:ℝ) ≤ log 49))
      linarith
  have ab : ∀ s, 0 ≤ s → s ≤ 3 → 1/5 ≤ za (2/7) s ∧ za 14 s ≤ 14 ∧ za (2/7) s < za 14 s := fun s s0 s3 => by
    have h := za_pos B0 AB s0
    refine ⟨?_, ?_, h.2.2⟩
    · unfold za; rw [le_div_iff₀ (by positivity)]; linarith
    · unfold za; rw [div_le_iff₀ (by positivity)]; linarith
  -- L and its values
  set L : ℕ → ℝ → ℝ := fun n s => Lf 14 (2/7) c n s with hL
  have Lform : ∀ (ν s : ℝ), Lf 14 (2/7) c ν s
      = za (2/7) s + (za 14 s - za (2/7) s)/(1 + th 14 (2/7) c ν s) := fun ν s => by
    have : (1 + th 14 (2/7) c ν s) ≠ 0 := by
      have : 0 < th 14 (2/7) c ν s := exp_pos _
      positivity
    unfold Lf; field_simp; ring
  have thR : ∀ (ν s : ℝ), 0 ≤ s → s ≤ 3 → th 14 (2/7) c ν s = exp (R s * (ν - f s)) := fun ν s s0 s3 => by
    unfold th; rw [(cRf s s0 s3).1]
    congr 1; simp only [hR]; ring
  have bev : za (2/7) t = bS t := rfl
  -- the barrier
  have up : ∀ n ≤ M, ∀ s ∈ Icc (0:ℝ) 3, lv gm n s ≤ L n s + 1/2000 := by
    have ex : ∀ (n : ℕ) (s : ℝ), ∃ D, 0 ≤ s → HasDerivAt (L n) D s ∧
        D = -(L n s)^2/2 + n * L n s * (Lf 14 (2/7) c ((n:ℝ)-1) s - L n s)
          + th 14 (2/7) c n s * (za 14 s - za (2/7) s)/(1 + th 14 (2/7) c n s)^2
            * ((1+1/8) * f s * (za 14 s - za (2/7) s)/2 - ((n:ℝ)+1) * (za 14 s - za (2/7) s)/2) := by
      intro n s
      by_cases s0 : 0 ≤ s
      · obtain ⟨D, hD, e⟩ := resid B0 AB s0 (cf_deriv (f0 := f0) (η := 1/8) B0 AB s0) (n:ℝ)
        refine ⟨D, fun _ => ⟨hD, ?_⟩⟩
        simp only [hL, hc, hf]; linarith
      · exact ⟨0, fun h => absurd h s0⟩
    choose D hD using ex
    refine lat_compT gp (fun n s => L n s + 1/2000) D M 3
      (fun n _ s s0 => ((hD n s s0).1.add_const _).hasDerivWithinAt) ?_ ?_
    · intro n nM s hs
      have s0 := hs.1
      have s3 := hs.2
      rw [(hD n s s0).2]
      set x := th 14 (2/7) c n s with hx
      set a := za 14 s with ha
      set b := za (2/7) s with hb
      obtain ⟨b5, a14, ba⟩ := ab s s0 s3
      rw [← ha] at a14 ba
      rw [← hb] at b5 ba
      have x0 : 0 < x := exp_pos _
      have b0 : 0 < b := by linarith
      have a0 : 0 < a := by linarith
      have Ln : L n s = b + (a-b)/(1+x) := Lform n s
      have Lge : b ≤ L n s := by
        rw [Ln]
        have : 0 ≤ (a-b)/(1+x) := div_nonneg (by linarith) (by linarith)
        linarith
      -- the difference to the neighbour
      set Δ : ℝ := (n:ℝ) * (Lf 14 (2/7) c ((n:ℝ)-1) s - L n s) with hΔ
      have nb : (n:ℝ) * (L (n-1) s + 1/2000 - (L n s + 1/2000)) = Δ := by
        rcases Nat.eq_zero_or_pos n with z | z
        · simp [hΔ, z]
        · have : ((n-1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
          simp only [hΔ, hL, this]; ring
      have diff : Lf 14 (2/7) c ((n:ℝ)-1) s - L n s = x * (a-b)^2/((a + b*x) * (1+x)) := by
        have shift : th 14 (2/7) c ((n:ℝ)-1) s = x * (b/a) := by
          have h := za_pos B0 AB s0
          have e : exp (-(Rf 14 (2/7) s)) = b/a := by
            unfold Rf
            rw [exp_neg, exp_log (div_pos h.2.1 h.1), inv_div]
          rw [← e, hx]; unfold th; rw [← exp_add]; congr 1; ring
        have r : (1 + x * (b/a)) ≠ 0 := by
          have : 0 < x * (b/a) := mul_pos x0 (div_pos b0 a0)
          positivity
        have q : a + b * x ≠ 0 := by
          have := mul_pos b0 x0
          positivity
        have p : (1:ℝ) + x ≠ 0 := by positivity
        have a0' := a0.ne'
        have e1 : Lf 14 (2/7) c ((n:ℝ)-1) s = (a^2 + b^2 * x)/(a + b * x) := by
          unfold Lf
          rw [shift, ← ha, ← hb, div_eq_div_iff r q]
          field_simp
        have e2 : L n s = (a + b * x)/(1 + x) := rfl
        rw [e1, e2]; field_simp; ring
      have goal2 : -(L n s + 1/2000)^2/2 + (L n s + 1/2000) * Δ ≤
          -(L n s)^2/2 + L n s * Δ + x * (a-b)/(1+x)^2 * ((1+1/8) * f s * (a-b)/2 - ((n:ℝ)+1) * (a-b)/2) := by
        have Eq : x * (a-b)/(1+x)^2 * ((1+1/8) * f s * (a-b)/2 - ((n:ℝ)+1) * (a-b)/2)
            = x * (a-b)^2/(1+x)^2 * ((9/8 * f s - n - 1)/2) := by ring
        rw [Eq]
        have need : (1/2000) * Δ ≤ x * (a-b)^2/(1+x)^2 * ((9/8 * f s - n - 1)/2) + (1/2000) * L n s := by
          have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
          have sq0 : 0 ≤ (a-b)^2 := sq_nonneg _
          have sq1 : (a-b)^2 ≤ 196 := by nlinarith
          rcases le_or_gt ((n:ℝ)+1) (17/16 * f s) with near | far
          · -- near
            have Δle : Δ ≤ n * (x * (a-b)^2/(b * (1+x)^2)) := by
              rw [hΔ, diff]
              refine mul_le_mul_of_nonneg_left ?_ n0
              refine div_le_div_of_nonneg_left (mul_nonneg x0.le sq0) (by positivity) ?_
              have : b * (1+x) ≤ a + b * x := by nlinarith
              calc b * (1+x)^2 = (b * (1+x)) * (1+x) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
            set P : ℝ := x * (a-b)^2/(1+x)^2 with hP
            have P0 : 0 ≤ P := div_nonneg (mul_nonneg x0.le sq0) (sq_nonneg _)
            have e : (n:ℝ) * (x * (a-b)^2/(b * (1+x)^2)) = P * (n/b) := by
              rw [hP]; field_simp
            rw [e] at Δle
            have nb' : (n:ℝ)/b ≤ 5 * n := by
              rw [div_le_iff₀ b0]; nlinarith
            have h1 : (1/2000) * Δ ≤ P * (n/400) := by
              have := mul_le_mul_of_nonneg_left nb' P0
              have := mul_le_mul_of_nonneg_left (Δle.trans this) (by norm_num : (0:ℝ) ≤ 1/2000)
              linarith
            have h2 : P * (n/400) ≤ P * ((9/8 * f s - n - 1)/2) :=
              mul_le_mul_of_nonneg_left (by linarith) P0
            have : 0 ≤ (1/2000) * L n s := mul_nonneg (by norm_num) (by linarith)
            linarith
          · -- far
            have nMr : (n:ℝ) ≤ M := by exact_mod_cast nM
            have big : 20000000 * ((M:ℝ)+1) ≤ x := by
              have cr := cRf s s0 s3
              have R1 := Rlo s s0 s3
              have R2 := Rhi s s0
              have h1 : f0 * log 49 / 16 - log 49 ≤ R s * ((n:ℝ) - f s) := by
                have : R s * (f s/16 - 1) ≤ R s * ((n:ℝ) - f s) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                have e : R s * (f s/16 - 1) = c s/16 - R s := by rw [cr.1]; ring
                linarith [cr.2]
              set y : ℝ := M/100 with hy
              have y100 : 100 ≤ y := by rw [hy]; linarith
              have h2 : y ≤ f0 * log 49 / 16 - log 49 := by
                have f18 : (M:ℝ)/18 ≤ f0 := by rw [hf0, hy1]; linarith
                have : (M:ℝ)/288 - 1 ≤ f0/16 - 1 := by linarith
                have e : f0 * log 49 / 16 - log 49 = log 49 * (f0/16 - 1) := by ring
                rw [e, hy]
                have h3 : 3 * ((M:ℝ)/288 - 1) ≤ log 49 * (f0/16 - 1) :=
                  mul_le_mul L49 this (by linarith) (by linarith)
                linarith
              have ex : exp y ≤ x := by
                rw [hx, thR _ _ s0 s3, exp_le_exp]; linarith
              have e8 := Real.pow_div_factorial_le_exp y (by linarith) 8
              have y7 : (100:ℝ)^7 ≤ y^7 := pow_le_pow_left₀ (by norm_num) y100 7
              have y8 : (100:ℝ)^7 * y ≤ y^8 := by
                rw [pow_succ y 7]; exact mul_le_mul_of_nonneg_right y7 (by linarith)
              have fac : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
              rw [fac] at e8
              have : 20000000 * ((M:ℝ)+1) ≤ y^8/40320 := by
                rw [le_div_iff₀ (by norm_num)]
                have eM : (M:ℝ) = 100 * y := by rw [hy]; ring
                refine le_trans ?_ y8
                rw [eM]; nlinarith
              exact this.trans (e8.trans ex)
            have Elo : -(196 * ((M:ℝ)+1)/(2*x)) ≤ x * (a-b)^2/(1+x)^2 * ((9/8 * f s - n - 1)/2) := by
              have P1 : x * (a-b)^2/(1+x)^2 ≤ 196/x := by
                rw [div_le_div_iff₀ (by positivity) x0]
                have h1 : x * (a-b)^2 * x ≤ 196 * x^2 := by
                  have := mul_le_mul_of_nonneg_right sq1 (sq_nonneg x)
                  linarith
                have h2 : x^2 ≤ (1+x)^2 := by nlinarith
                linarith
              have P0 : 0 ≤ x * (a-b)^2/(1+x)^2 := div_nonneg (mul_nonneg x0.le sq0) (sq_nonneg _)
              have f0' : 0 ≤ f s := by
                rw [fY s s0]
                have l0 : 0 ≤ log ((14/(1+14*s/2)) / bS s) := le_trans zero_le_one (Rlo s s0 s3)
                unfold YS
                exact mul_nonneg M0.le (mul_nonneg (by norm_num)
                  (rpow_nonneg (div_nonneg (by linarith) l0) _))
              have h1 : -(((M:ℝ)+1)/2) ≤ (9/8 * f s - n - 1)/2 := by linarith
              have h2 := mul_le_mul_of_nonneg_left h1 P0
              have h3 := mul_le_mul_of_nonneg_right P1 (show (0:ℝ) ≤ ((M:ℝ)+1)/2 by positivity)
              have e : 196/x * (((M:ℝ)+1)/2) = 196 * ((M:ℝ)+1)/(2*x) := by field_simp
              linarith
            have Δle : Δ ≤ M * (196/(b*x)) := by
              rw [hΔ, diff]
              refine mul_le_mul nMr ?_ (div_nonneg (mul_nonneg x0.le sq0) (by positivity)) M0.le
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : (b*x) * x ≤ (a + b*x) * (1+x) := by
                have : b * x ≤ a + b * x := by linarith
                exact mul_le_mul this (by linarith) x0.le (by positivity)
              have h2 := mul_le_mul sq1 h1 (by positivity) (by norm_num)
              linarith
            have h1 : (1/2000) * Δ ≤ 196 * (M:ℝ)/(400*x) := by
              have e : (M:ℝ) * (196/(b*x)) = (196 * M/x) * (1/b) := by field_simp
              have bi : 1/b ≤ 5 := by rw [div_le_iff₀ b0]; linarith
              have := mul_le_mul_of_nonneg_left bi (show (0:ℝ) ≤ 196 * M/x by positivity)
              have := mul_le_mul_of_nonneg_left (Δle.trans (e ▸ this)) (by norm_num : (0:ℝ) ≤ 1/2000)
              have e2 : (1/2000) * (196 * (M:ℝ)/x * 5) = 196 * (M:ℝ)/(400*x) := by field_simp; ring
              linarith
            have h2 : 196 * (M:ℝ)/(400*x) + 196 * ((M:ℝ)+1)/(2*x) ≤ 1/10000 := by
              have e : 196 * (M:ℝ)/(400*x) + 196 * ((M:ℝ)+1)/(2*x) = (196 * M/400 + 98 * ((M:ℝ)+1))/x := by
                field_simp; ring
              rw [e, div_le_iff₀ x0]; linarith
            have h3 : 1/10000 ≤ (1/2000) * L n s := by linarith
            linarith
        nlinarith [need]
      have e : (n:ℝ) * (L n s + 1/2000) * (L (n-1) s + 1/2000 - (L n s + 1/2000)) = (L n s + 1/2000) * Δ := by
        rw [← nb]; ring
      have e' : (n:ℝ) * L n s * (Lf 14 (2/7) c ((n:ℝ)-1) s - L n s) = L n s * Δ := by rw [hΔ]; ring
      rw [e, e']; exact goal2
    · intro n nM
      have s3 : (0:ℝ) ≤ 3 := by norm_num
      have Ln : L n 0 = za (2/7) 0 + (za 14 0 - za (2/7) 0)/(1 + th 14 (2/7) c n 0) := Lform n 0
      have a0 : za 14 0 = 14 := by simp [za]
      have b0 : za (2/7) 0 = 2/7 := by simp [za]
      rw [a0, b0] at Ln
      set x := th 14 (2/7) c n 0 with hx
      have x0 : 0 < x := exp_pos _
      show gS ((n:ℝ)/M) ≤ L n 0 + 1/2000
      rcases le_or_gt (1/18) ((n:ℝ)/M) with h | h
      · rw [gS_right h, Ln]
        have : (0:ℝ) ≤ (14 - 2/7)/(1+x) := div_nonneg (by norm_num) (by linarith)
        linarith
      · have nlt : (n:ℝ) < 1/18 * M := by rwa [div_lt_iff₀ M0] at h
        have small : x ≤ 1/28000 := by
          have f1 : f 0 = f0 := by
            have q : Rf 14 (2/7) 0 / Rf 14 (2/7) 0 = 1 := div_self (by rw [show Rf 14 (2/7) 0 = log 49 from R00]; linarith)
            simp only [hf, ff]; rw [q, one_rpow, mul_one]
          have h1 : x ≤ exp (-30) := by
            rw [hx, thR _ _ le_rfl s3, exp_le_exp, R00, f1]
            have h2 : (n:ℝ) - f0 ≤ -10 := by rw [hf0, hy1]; linarith
            have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ log 49 by linarith)
            linarith
          refine h1.trans ?_
          have e4 := Real.pow_div_factorial_le_exp (30:ℝ) (by norm_num) 4
          have : (28000:ℝ) ≤ exp 30 := le_trans (by norm_num [Nat.factorial]) e4
          rw [exp_neg, one_div]
          exact inv_anti₀ (by norm_num) this
        have : 14 - 1/2000 ≤ L n 0 := by
          rw [Ln]
          have h1 : (14 - 1/2000 - 2/7 : ℝ) ≤ (14 - 2/7)/(1+x) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          linarith
        linarith [gS_le ((n:ℝ)/M)]
  intro n nM front
  have h := up n nM t ⟨t0, t3⟩
  set x := th 14 (2/7) c n t with hx
  have x0 : 0 < x := exp_pos _
  have Ln : L n t = za (2/7) t + (za 14 t - za (2/7) t)/(1+x) := Lform n t
  obtain ⟨b5, a14, ba⟩ := ab t t0 t3
  have large : 28000 ≤ x := by
    have R1 := Rlo t t0 t3
    have h1 : (M:ℝ)/100 ≤ (n:ℝ) - f t := by
      rw [fY t t0]
      have := (le_div_iff₀ M0).1 front
      nlinarith
    have h2 : (100:ℝ) ≤ R t * ((n:ℝ) - f t) := by
      have : (100:ℝ) ≤ (n:ℝ) - f t := by linarith
      calc (100:ℝ) = 1 * 100 := by norm_num
        _ ≤ _ := mul_le_mul R1 this (by norm_num) (by linarith)
    have h3 : exp 100 ≤ x := by rw [hx, thR _ _ t0 t3, exp_le_exp]; exact h2
    have e4 := Real.pow_div_factorial_le_exp (100:ℝ) (by norm_num) 4
    exact le_trans (le_trans (by norm_num [Nat.factorial]) e4) h3
  have : L n t ≤ za (2/7) t + 1/2000 := by
    rw [Ln]
    have : (za 14 t - za (2/7) t)/(1+x) ≤ 1/2000 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  rw [← bev]; linarith

end Exit.Path

#print axioms Exit.Path.barrier_bound
