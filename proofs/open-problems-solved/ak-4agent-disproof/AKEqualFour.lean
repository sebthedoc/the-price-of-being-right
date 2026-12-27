import Mathlib

/-! # Anthropelos–Kardaras: uniqueness from pointwise positive definiteness, and four agents with
equal risk tolerances, on an arbitrary probability space

`n = m+1` agents. `u : Fin m → ℝ` parametrises the state-wise allocations (`w_i = u_i`, last
`w = m - ∑u`). -/

namespace AKPD

open Real Filter Topology Set MeasureTheory

/-- Pointwise positive definiteness of the single-state Jacobian (`Σ δ_i = 1`). -/
def PD (m : ℕ) (d : Fin (m+1) → ℝ) : Prop :=
  ∀ w g : Fin (m+1) → ℝ, (∀ i, 0 < w i) → ∑ i, w i = m → ∑ i, g i = 0 → g ≠ 0 →
    0 < ∑ i, g i * (w i / (w i + d i) * (g i + d i *
          (-(∑ j, w j / (w j + d j) * g j) / ∑ j, d j * (w j / (w j + d j))))
        - (w i - (1 - d i)) *
          (-(∑ j, w j / (w j + d j) * g j) / ∑ j, d j * (w j / (w j + d j))))

variable {m : ℕ}

abbrev V (m : ℕ) := Fin m → ℝ
abbrev Full (m : ℕ) := Fin (m+1) → ℝ

noncomputable def io (m : ℕ) : V m →L[ℝ] Full m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.snoc v (-∑ i, v i)
      map_add' := fun u v => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Finset.sum_add_distrib]; ring
        · simp
      map_smul' := fun c v => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Finset.mul_sum]
        · simp }

noncomputable def pr (m : ℕ) : Full m →L[ℝ] V m :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

@[simp] lemma io_cast (v : V m) (i : Fin m) : io m v i.castSucc = v i := by
  show (Fin.snoc v (-∑ i, v i) : Full m) i.castSucc = v i
  simp

@[simp] lemma io_last (v : V m) : io m v (Fin.last m) = -∑ i, v i := by
  show (Fin.snoc v (-∑ i, v i) : Full m) (Fin.last m) = _
  simp

@[simp] lemma pr_apply (x : Full m) (i : Fin m) : pr m x i = x i.castSucc := rfl

lemma pr_io (v : V m) : pr m (io m v) = v := by funext i; simp

lemma io_sum (v : V m) : ∑ i, io m v i = 0 := by
  rw [Fin.sum_univ_castSucc]; simp

lemma io_pr {x : Full m} (h : ∑ i, x i = 0) : io m (pr m x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_castSucc] at h
    simp only [io_last, pr_apply]; linarith
  · simp

noncomputable def base (m : ℕ) : Full m := Pi.single (Fin.last m) (m:ℝ)

noncomputable def wv (u : V m) : Full m := base m + io m u

lemma wv_sum (u : V m) : ∑ i, wv u i = m := by
  simp [wv, base, Finset.sum_add_distrib, io_sum]

lemma pr_wv (u : V m) : pr m (wv u) = u := by
  funext i; simp [wv, base, (Fin.castSucc_lt_last i).ne]

lemma wv_pr {x : Full m} (h : ∑ i, x i = m) : wv (pr m x) = x := by
  have e : pr m x = pr m (x - base m) := by
    funext i; simp [base, (Fin.castSucc_lt_last i).ne]
  have s : ∑ i, (x - base m) i = 0 := by
    simp [base, Finset.sum_sub_distrib, h]
  unfold wv; rw [e, io_pr s]; abel

def T (m : ℕ) : Set (V m) := {u | ∀ i, 0 < wv u i}

lemma cont_wv (i : Fin (m+1)) : Continuous fun u : V m => wv u i :=
  (continuous_apply i).comp (continuous_const.add (io m).continuous)

lemma isOpen_T : IsOpen (T m) := by
  have e : T m = ⋂ i, {u | 0 < wv u i} := by ext; simp [T]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (cont_wv i)

variable (d : Full m)

noncomputable def lam (u : V m) : ℝ := ∑ i, d i * log (wv u i)

noncomputable def hfull (u : V m) : Full m := fun i => wv u i + d i * log (wv u i) - d i * lam d u

noncomputable def Psi (u : V m) : V m := pr m (hfull d u)

variable {d}

lemma hfull_sum (hsum : ∑ i, d i = 1) (u : V m) : ∑ i, hfull d u i = m := by
  unfold hfull
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, wv_sum, ← Finset.sum_mul, hsum, one_mul]
  unfold lam; ring

lemma full_eq (hsum : ∑ i, d i = 1) {u b : V m} (h : Psi d u = b) : hfull d u = wv b := by
  rw [← h]; exact (wv_pr (hfull_sum hsum u)).symm

lemma le_of_h_le {a x y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (h : x + a * log x ≤ y + a * log y) : x ≤ y := by
  by_contra hc
  rw [not_le] at hc
  have := mul_lt_mul_of_pos_left (log_lt_log hy hc) ha
  linarith

lemma Psi_injOn (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = 1) : InjOn (Psi d) (T m) := by
  intro u hu v hv h
  have key : ∀ u v : V m, u ∈ T m → v ∈ T m → Psi d u = Psi d v → lam d v ≤ lam d u →
      u = v := by
    intro u v hu hv h hl
    have f := full_eq hsum h
    have g := full_eq hsum (rfl : Psi d v = Psi d v)
    have le : ∀ i, wv v i ≤ wv u i := by
      intro i
      refine le_of_h_le (hd i) (hu i) ?_
      have e : hfull d u i = hfull d v i := by rw [f, g]
      simp only [hfull] at e
      have := mul_le_mul_of_nonneg_left hl (hd i).le
      linarith
    have eq : ∀ i, wv v i = wv u i := by
      intro i
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i => wv u i - wv v i) (fun i _ => sub_nonneg.mpr (le i))).mp
        (by rw [Finset.sum_sub_distrib, wv_sum, wv_sum, sub_self])
      linarith [h0 i (Finset.mem_univ i)]
    rw [← pr_wv u, ← pr_wv v]
    congr 1; funext i; exact (eq i).symm
  rcases le_total (lam d v) (lam d u) with hl | hl
  · exact key u v hu hv h hl
  · exact (key v u hv hu h.symm hl).symm

lemma exists_phi (a : ℝ) (ha : 0 < a) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ y, 0 < φ y) ∧ (∀ y, φ y + a * log (φ y) = y) ∧
      (∀ x, 0 < x → φ (x + a * log x) = x) := by
  let f : ℝ → ℝ := fun s => exp s + a * s
  have hm : StrictMono f := fun x y h => by
    have h1 := exp_lt_exp.mpr h
    have h2 := mul_lt_mul_of_pos_left h ha
    simp only [f]; linarith
  have hc : Continuous f := continuous_exp.add (continuous_const.mul continuous_id)
  have hs : Function.Surjective f := by
    refine hc.surjective ?_ ?_
    · exact tendsto_exp_atTop.atTop_add_atTop (tendsto_id.const_mul_atTop ha)
    · exact tendsto_exp_atBot.add_atBot (tendsto_id.const_mul_atBot ha)
  let e := hm.orderIsoOfSurjective f hs
  have he : ∀ y, f (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun y => exp (e.symm y), continuous_exp.comp e.symm.continuous, fun _ => exp_pos _,
    fun y => by rw [log_exp]; exact he y, fun x hx => ?_⟩
  have : e.symm (x + a * log x) = log x := by
    apply hm.injective
    rw [he]; simp only [f, exp_log hx]
  show exp (e.symm (x + a * log x)) = x
  rw [this, exp_log hx]

lemma Psi_surj (hm : 1 ≤ m) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = 1) (b : V m) :
    ∃ u ∈ T m, Psi d u = b := by
  choose φ cφ pφ eφ iφ using fun i => exists_phi (d i) (hd i)
  set g : ℝ → ℝ := fun L => ∑ i, φ i (wv b i + d i * L) with hg
  have cg : Continuous g :=
    continuous_finsetSum _ fun i _ => (cφ i).comp (by fun_prop)
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have hhi : ∃ L, (m:ℝ) ≤ g L := by
    set L := ((m:ℝ) + d 0 * log m - wv b 0) / d 0 with hL
    refine ⟨L, ?_⟩
    have h : wv b 0 + d 0 * L = (m:ℝ) + d 0 * log m := by
      have := (hd 0).ne'
      rw [hL]; field_simp; ring
    have e : φ 0 (wv b 0 + d 0 * L) = m := by rw [h]; exact iφ 0 _ mpos
    calc (m:ℝ) = φ 0 (wv b 0 + d 0 * L) := e.symm
      _ ≤ g L := Finset.single_le_sum (f := fun i => φ i (wv b i + d i * L))
          (fun i _ => (pφ i _).le) (Finset.mem_univ 0)
  have hlo : ∃ L, g L ≤ (m:ℝ) := by
    set c : ℝ := m / (m+1) with hc
    have cpos : 0 < c := by positivity
    set k : Fin (m+1) → ℝ := fun i => (c + d i * log c - wv b i) / d i with hk
    set L := Finset.univ.inf' Finset.univ_nonempty k with hL
    refine ⟨L, ?_⟩
    have one : ∀ i, φ i (wv b i + d i * L) ≤ c := by
      intro i
      refine le_of_h_le (hd i) cpos ?_
      rw [eφ i]
      have h : L ≤ k i := Finset.inf'_le _ (Finset.mem_univ i)
      simp only [hk] at h
      rw [le_div_iff₀ (hd i)] at h
      linarith
    calc g L ≤ ∑ _i : Fin (m+1), c := Finset.sum_le_sum fun i _ => one i
      _ = m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
          push_cast
          field_simp
  obtain ⟨Lh, hLh⟩ := hhi
  obtain ⟨Ll, hLl⟩ := hlo
  obtain ⟨L, hL⟩ : (m:ℝ) ∈ range g :=
    mem_range_of_exists_le_of_exists_ge cg ⟨Ll, hLl⟩ ⟨Lh, hLh⟩
  set x : Full m := fun i => φ i (wv b i + d i * L) with hx
  have xs : ∑ i, x i = m := hL
  have hw : wv (pr m x) = x := wv_pr xs
  have q : ∀ i, x i + d i * log (x i) = wv b i + d i * L := fun i => eφ i _
  have hlam : lam d (pr m x) = L := by
    have : ∑ i, (x i + d i * log (x i)) = ∑ i, (wv b i + d i * L) :=
      Finset.sum_congr rfl fun i _ => q i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, xs, wv_sum, ← Finset.sum_mul, hsum,
      one_mul] at this
    unfold lam
    rw [hw]; linarith
  refine ⟨pr m x, fun i => by rw [hw]; exact pφ i _, ?_⟩
  have e : hfull d (pr m x) = wv b := by
    funext i
    simp only [hfull, hw, hlam]; linarith [q i]
  unfold Psi
  rw [e, pr_wv]

noncomputable def W (d : Full m) : V m → V m := Function.invFunOn (Psi d) (T m)

lemma W_spec (hm : 1 ≤ m) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = 1) (b : V m) :
    W d b ∈ T m ∧ Psi d (W d b) = b :=
  Function.invFunOn_pos (Psi_surj hm hd hsum b)

lemma W_Psi (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = 1) {u : V m} (hu : u ∈ T m) :
    W d (Psi d u) = u :=
  (Psi_injOn hd hsum).leftInvOn_invFunOn hu

/-! ## Derivatives -/

noncomputable def gi (i : Fin (m+1)) : V m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) i).comp (io m)

@[simp] lemma gi_apply (i : Fin (m+1)) (v : V m) : gi i v = io m v i := rfl

variable (d)

noncomputable def be (u : V m) (i : Fin (m+1)) : ℝ := wv u i / (wv u i + d i)
noncomputable def Ss (u : V m) : ℝ := ∑ i, d i * be d u i
noncomputable def Lm (u : V m) : V m →L[ℝ] ℝ := -(Ss d u)⁻¹ • ∑ i, be d u i • gi i
noncomputable def zD (u : V m) : V m →L[ℝ] Full m :=
  ContinuousLinearMap.pi fun i => be d u i • (gi i + d i • Lm d u)
noncomputable def DW (u : V m) : V m →L[ℝ] V m := (pr m).comp (zD d u)
noncomputable def lamD (u : V m) : V m →L[ℝ] ℝ := ∑ i, d i • ((wv u i)⁻¹ • gi i)
noncomputable def PsiD (u : V m) : V m →L[ℝ] V m :=
  (pr m).comp (ContinuousLinearMap.pi fun i => gi i + d i • ((wv u i)⁻¹ • gi i) - d i • lamD d u)
noncomputable def DF (u : V m) : V m →L[ℝ] V m :=
  (pr m).comp (ContinuousLinearMap.pi fun i => (gi i).comp (DW d u)
    - (wv u i - (1 - d i)) • Lm d u)

variable {d}

lemma Lm_apply (u v : V m) : Lm d u v = -(∑ i, be d u i * io m v i) / Ss d u := by
  simp [Lm, div_eq_inv_mul]

lemma zD_apply (u v : V m) (i : Fin (m+1)) :
    zD d u v i = be d u i * (io m v i + d i * Lm d u v) := rfl

lemma be_pos (hd : ∀ i, 0 < d i) {u : V m} (hu : u ∈ T m) (i : Fin (m+1)) : 0 < be d u i :=
  div_pos (hu i) (add_pos (hu i) (hd i))

lemma be_le (hd : ∀ i, 0 < d i) {u : V m} (hu : u ∈ T m) (i : Fin (m+1)) : be d u i ≤ 1 := by
  unfold be
  rw [div_le_one (add_pos (hu i) (hd i))]
  linarith [hd i]

lemma Ss_pos (hd : ∀ i, 0 < d i) {u : V m} (hu : u ∈ T m) : 0 < Ss d u :=
  Finset.sum_pos (fun i _ => mul_pos (hd i) (be_pos hd hu i)) Finset.univ_nonempty

lemma zD_sum (hd : ∀ i, 0 < d i) {u : V m} (hu : u ∈ T m) (v : V m) :
    ∑ i, zD d u v i = 0 := by
  have e : ∑ i, zD d u v i = ∑ i, be d u i * io m v i + ∑ i, be d u i * (d i * Lm d u v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [zD_apply u v i]; exact mul_add _ _ _
  have : ∑ i, be d u i * (d i * Lm d u v) = Ss d u * Lm d u v := by
    unfold Ss; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, this, Lm_apply, mul_div_cancel₀ _ (Ss_pos hd hu).ne']
  ring

lemma io_DW (hd : ∀ i, 0 < d i) {u : V m} (hu : u ∈ T m) (v : V m) :
    io m (DW d u v) = zD d u v := io_pr (zD_sum hd hu v)

lemma lamD_DW (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = 1) {u : V m} (hu : u ∈ T m) (v : V m) :
    lamD d u (DW d u v) = Lm d u v ∧ PsiD d u (DW d u v) = v := by
  set L := Lm d u v with hL
  have key : ∀ i, d i * ((wv u i)⁻¹ * zD d u v i) = io m v i + d i * L - zD d u v i := by
    intro i
    have h1 := (hu i).ne'
    have h2 := (add_pos (hu i) (hd i)).ne'
    rw [zD_apply, ← hL]
    unfold be
    field_simp
    ring
  have l : lamD d u (DW d u v) = L := by
    have e : lamD d u (DW d u v) = ∑ i, d i * ((wv u i)⁻¹ * zD d u v i) := by
      simp [lamD, io_DW hd hu]
    rw [e]
    simp only [key]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, io_sum, zD_sum hd hu, ← Finset.sum_mul,
      hsum]
    ring
  refine ⟨l, ?_⟩
  funext j
  have e : PsiD d u (DW d u v) j = zD d u v j.castSucc
      + d j.castSucc * ((wv u j.castSucc)⁻¹ * zD d u v j.castSucc) - d j.castSucc * L := by
    simp [PsiD, io_DW hd hu, l]
  rw [e, key, io_cast]; ring

lemma hasStrict_wv (i : Fin (m+1)) (u : V m) :
    HasStrictFDerivAt (fun u : V m => wv u i) (gi i) u := by
  have h := (gi i).hasStrictFDerivAt (x := u)
  exact h.const_add (base m i)

lemma hasStrict_lam {u : V m} (hu : u ∈ T m) : HasStrictFDerivAt (lam d) (lamD d u) u :=
  HasStrictFDerivAt.fun_sum fun i _ => ((hasStrict_wv i u).log (hu i).ne').const_mul (d i)

lemma hasStrict_Psi {u : V m} (hu : u ∈ T m) : HasStrictFDerivAt (Psi d) (PsiD d u) u := by
  have h : HasStrictFDerivAt (hfull d)
      (ContinuousLinearMap.pi fun i => gi i + d i • ((wv u i)⁻¹ • gi i) - d i • lamD d u) u := by
    refine hasStrictFDerivAt_pi.mpr fun i => ?_
    exact ((hasStrict_wv i u).add (((hasStrict_wv i u).log (hu i).ne').const_mul (d i))).sub
      ((hasStrict_lam hu).const_mul (d i))
  exact (pr m).hasStrictFDerivAt.comp u h

lemma hasStrict_W (hm : 1 ≤ m) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = 1) (b : V m) :
    HasStrictFDerivAt (W d) (DW d (W d b)) b := by
  obtain ⟨hu, hb⟩ := W_spec hm hd hsum b
  set u := W d b with hudef
  have surj : Function.Surjective (PsiD d u) := fun v => ⟨DW d u v, (lamD_DW hd hsum hu v).2⟩
  have inj : Function.Injective (PsiD d u) :=
    (LinearMap.injective_iff_surjective (f := (PsiD d u).toLinearMap)).mpr surj
  let e : V m ≃L[ℝ] V m :=
    (LinearEquiv.ofInjectiveEndo (PsiD d u).toLinearMap inj).toContinuousLinearEquiv
  have he : (e : V m →L[ℝ] V m) = PsiD d u := by
    apply ContinuousLinearMap.ext; intro v; rfl
  have h1 : HasStrictFDerivAt (Psi d) (e : V m →L[ℝ] V m) u := he ▸ hasStrict_Psi hu
  have h2 : ∀ᶠ x in 𝓝 u, W d (Psi d x) = x :=
    Filter.eventually_of_mem (isOpen_T.mem_nhds hu) fun x hx => W_Psi hd hsum hx
  have h3 := h1.to_local_left_inverse h2
  rw [hb] at h3
  have : (e.symm : V m →L[ℝ] V m) = DW d u := by
    refine ContinuousLinearMap.ext fun v => e.injective ?_
    show e (e.symm v) = e (DW d u v)
    rw [e.apply_symm_apply]
    exact ((lamD_DW hd hsum hu v).2).symm
  rwa [this] at h3

/-! ## The equilibrium map on a general probability space -/

variable {α : Type*} [MeasurableSpace α]

noncomputable def kap (d : Full m) : ℝ := ∑ i, d i * log (1 - d i)
noncomputable def cst (d : Full m) : Full m := fun i => (1 - d i) + d i * log (1 - d i) - d i * kap d

noncomputable def bm (d : Full m) (Cs : Fin (m+1) → α → ℝ) (t : ℝ) (y : V m) (x : α) : V m :=
  y + t • pr m (fun i => Cs i x) + pr m (cst d)

noncomputable def st (d : Full m) (Cs : Fin (m+1) → α → ℝ) (t : ℝ) (y : V m) (x : α) : V m :=
  W d (bm d Cs t y x)
noncomputable def ee (d : Full m) (Cs : Fin (m+1) → α → ℝ) (t : ℝ) (y : V m) (x : α) : ℝ :=
  exp (-lam d (st d Cs t y x))
noncomputable def cc (d : Full m) (u : V m) : Full m := fun i => wv u i - (1 - d i)
noncomputable def Fn (d : Full m) (Cs : Fin (m+1) → α → ℝ) (t : ℝ) (y : V m) (x : α) : V m :=
  ee d Cs t y x • pr m (cc d (st d Cs t y x))
noncomputable def dFn (d : Full m) (Cs : Fin (m+1) → α → ℝ) (t : ℝ) (y : V m) (x : α) :
    V m →L[ℝ] V m := ee d Cs t y x • DF d (st d Cs t y x)

abbrev I01 := Icc (0:ℝ) 1

noncomputable def GG (μ : Measure α) (d : Full m) (Cs : Fin (m+1) → α → ℝ) (v : I01 × V m) : V m :=
  ∫ x, Fn d Cs v.1 v.2 x ∂μ
noncomputable def dGG (μ : Measure α) (d : Full m) (Cs : Fin (m+1) → α → ℝ) (v : I01 × V m) :
    V m →L[ℝ] V m := ∫ x, dFn d Cs v.1 v.2 x ∂μ

noncomputable def rho (d : Full m) (Cs : Fin (m+1) → α → ℝ) (x : α) : ℝ :=
  ∑ i, (1 + exp (Cs i x / d i))

structure Data (μ : Measure α) (d : Full m) (Cs : Fin (m+1) → α → ℝ) : Prop where
  two : 1 ≤ m
  pos : ∀ i, 0 < d i
  sum : ∑ i, d i = 1
  meas : ∀ i, Measurable (Cs i)
  zero : ∀ x, ∑ i, Cs i x = 0
  int : ∀ i, Integrable (fun x => exp (Cs i x / d i)) μ

variable {Cs : Fin (m+1) → α → ℝ} {μ : Measure α}

lemma one_sub_pos (H : Data μ d Cs) (i : Fin (m+1)) : 0 < 1 - d i := by
  have : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by have := H.two; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have h : d i + d j ≤ ∑ k, d k := by
    rw [← Finset.sum_pair (f := d) (Ne.symm hj)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => (H.pos k).le
  linarith [H.pos j, H.sum]

lemma d_le_one (H : Data μ d Cs) (i : Fin (m+1)) : d i ≤ 1 := by linarith [one_sub_pos H i]

lemma cc_bound (H : Data μ d Cs) {u : V m} (hu : u ∈ T m) (i : Fin (m+1)) : |cc d u i| ≤ m+1 := by
  have a := hu i
  have b : wv u i ≤ m := by
    rw [← wv_sum u]
    exact Finset.single_le_sum (fun j _ => (hu j).le) (Finset.mem_univ i)
  have := one_sub_pos H i
  have := H.pos i
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  unfold cc
  rw [abs_le]; constructor <;> linarith

lemma cc_sum (H : Data μ d Cs) (u : V m) : ∑ i, cc d u i = 0 := by
  unfold cc
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, wv_sum, H.sum]
  simp

lemma wv_bm (H : Data μ d Cs) (t : ℝ) (y : V m) (x : α) (i : Fin (m+1)) :
    wv (bm d Cs t y x) i = io m y i + t * Cs i x + cst d i := by
  have cs : ∑ i, cst d i = m := by
    unfold cst
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, H.sum,
      ← Finset.sum_mul, H.sum]
    unfold kap
    simp
  have e : bm d Cs t y x = pr m (fun i => io m y i + t * Cs i x + cst d i) := by
    funext j; simp [bm]
  have s : ∑ i, (io m y i + t * Cs i x + cst d i) = m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, io_sum, ← Finset.mul_sum, H.zero, cs]
    ring
  rw [e, wv_pr s]

lemma eqs (H : Data μ d Cs) (t : ℝ) (y : V m) (x : α) (i : Fin (m+1)) :
    wv (st d Cs t y x) i + d i * log (wv (st d Cs t y x) i) - d i * lam d (st d Cs t y x)
      = io m y i + t * Cs i x + cst d i := by
  have h := (W_spec H.two H.pos H.sum (bm d Cs t y x)).2
  have f := congrFun (full_eq H.sum h) i
  rw [wv_bm H] at f
  exact f

lemma rho_pos (x : α) : 0 < rho d Cs x :=
  Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty

lemma rho_int [IsProbabilityMeasure μ] (H : Data μ d Cs) : Integrable (rho d Cs) μ :=
  integrable_finsetSum _ fun i _ => (integrable_const 1).add (H.int i)

lemma st_mem (H : Data μ d Cs) (t : ℝ) (y : V m) (x : α) : st d Cs t y x ∈ T m :=
  (W_spec H.two H.pos H.sum _).1

lemma cont_W (H : Data μ d Cs) : Continuous (W d) :=
  continuous_iff_continuousAt.mpr fun b =>
    (hasStrict_W H.two H.pos H.sum b).hasFDerivAt.continuousAt

lemma cont_st (H : Data μ d Cs) (x : α) : Continuous fun v : ℝ × V m => st d Cs v.1 v.2 x := by
  refine (cont_W H).comp ?_
  unfold bm; fun_prop

lemma meas_st (H : Data μ d Cs) (t : ℝ) (y : V m) : Measurable (st d Cs t y) := by
  refine (cont_W H).measurable.comp ?_
  have h : Measurable fun x => (fun i => Cs i x) := measurable_pi_iff.mpr H.meas
  have h2 : Measurable fun x => pr m (fun i => Cs i x) := (pr m).continuous.measurable.comp h
  unfold bm
  exact (measurable_const.add (h2.const_smul t)).add measurable_const

lemma contOn_lam : ContinuousOn (lam d) (T m) := fun _ hu =>
  (hasStrict_lam hu).hasFDerivAt.continuousAt.continuousWithinAt

lemma meas_lam : Measurable (lam d) := by
  unfold lam
  exact Finset.measurable_sum _ fun i _ => (measurable_log.comp (cont_wv i).measurable).const_mul _

lemma meas_ee (H : Data μ d Cs) (t : ℝ) (y : V m) : Measurable (ee d Cs t y) :=
  (meas_lam.comp (meas_st H t y)).neg.exp

lemma contOn_DF (H : Data μ d Cs) : ContinuousOn (DF d) (T m) := by
  have cw : ∀ i, ContinuousOn (fun u : V m => wv u i) (T m) := fun i => (cont_wv i).continuousOn
  have cb : ∀ i, ContinuousOn (fun u : V m => be d u i) (T m) := fun i =>
    (cw i).div ((cw i).add continuousOn_const) fun u hu => (add_pos (hu i) (H.pos i)).ne'
  have cS : ContinuousOn (fun u : V m => Ss d u) (T m) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (cb i)
  have cL : ∀ v : V m, ContinuousOn (fun u => Lm d u v) (T m) := by
    intro v
    simp only [Lm_apply]
    exact ((continuousOn_finsetSum _ fun i _ => (cb i).mul continuousOn_const).neg).div cS
      fun u hu => (Ss_pos H.pos hu).ne'
  refine continuousOn_clm_apply.mpr fun v => continuousOn_pi.mpr fun j => ?_
  have e : ∀ u ∈ T m, DF d u v j = be d u j.castSucc
      * (io m v j.castSucc + d j.castSucc * Lm d u v)
      - (wv u j.castSucc - (1 - d j.castSucc)) * Lm d u v := by
    intro u hu
    have h : DF d u v j = io m (DW d u v) j.castSucc
        - (wv u j.castSucc - (1 - d j.castSucc)) * Lm d u v := by simp [DF]
    rw [h, io_DW H.pos hu, zD_apply]
  refine ContinuousOn.congr ?_ e
  exact ((cb _).mul (continuousOn_const.add (continuousOn_const.mul (cL v)))).sub
    (((cw _).sub continuousOn_const).mul (cL v))

lemma meas_DF (H : Data μ d Cs) (t : ℝ) (y : V m) :
    AEStronglyMeasurable (fun x => DF d (st d Cs t y x)) μ := by
  have c : Continuous fun u : T m => DF d u.1 :=
    continuousOn_iff_continuous_restrict.mp (contOn_DF H)
  have h : Measurable fun x => (⟨st d Cs t y x, st_mem H t y x⟩ : T m) :=
    (meas_st H t y).subtype_mk
  exact (c.stronglyMeasurable.comp_measurable h).aestronglyMeasurable

lemma io_bound (v : V m) (i : Fin (m+1)) : |io m v i| ≤ (m+1) * ‖v‖ := by
  have one : ∀ j : Fin m, |v j| ≤ ‖v‖ := fun j => norm_le_pi_norm v j
  have v0 := norm_nonneg v
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [io_last, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => one j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) v0
  · rw [io_cast]
    refine (one j).trans ?_
    exact le_mul_of_one_le_left v0 (by linarith)

lemma bounds_DF (H : Data μ d Cs) : ∃ K, 0 ≤ K ∧ ∀ u ∈ T m,
    ‖DF d u‖ ≤ K ∧ ‖pr m (cc d u)‖ ≤ m+1 := by
  set S1 := ∑ i, 1 / d i with hS1
  have S10 : 0 ≤ S1 := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (H.pos i)).le
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  set A : ℝ := m + 1 with hA
  have A0 : 0 ≤ A := by positivity
  set K := A * (1 + S1) + A * (A * S1) with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨K, K0, fun u hu => ⟨?_, ?_⟩⟩
  swap
  · refine (pi_norm_le_iff_of_nonneg A0).mpr fun j => ?_
    exact cc_bound H hu _
  refine ContinuousLinearMap.opNorm_le_bound _ K0 fun v => ?_
  have v0 := norm_nonneg v
  have bp := fun i => be_pos H.pos hu i
  have hL : |Lm d u v| ≤ A * S1 * ‖v‖ := by
    rw [Lm_apply, abs_div, abs_neg, abs_of_pos (Ss_pos H.pos hu), div_le_iff₀ (Ss_pos H.pos hu)]
    have s : ∑ i, be d u i ≤ S1 * Ss d u := by
      unfold Ss
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have le : 1 / d i ≤ S1 :=
        Finset.single_le_sum (f := fun i => 1 / d i) (fun j _ => (one_div_pos.mpr (H.pos j)).le)
          (Finset.mem_univ i)
      have e : be d u i = (1 / d i) * (d i * be d u i) := by
        have := (H.pos i).ne'
        field_simp
      conv_lhs => rw [e]
      exact mul_le_mul_of_nonneg_right le (mul_pos (H.pos i) (bp i)).le
    calc |∑ i, be d u i * io m v i| ≤ ∑ i, |be d u i * io m v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, be d u i * (A * ‖v‖) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_pos (bp i)]
          exact mul_le_mul_of_nonneg_left (io_bound v i) (bp i).le
      _ = (∑ i, be d u i) * (A * ‖v‖) := by rw [Finset.sum_mul]
      _ ≤ (S1 * Ss d u) * (A * ‖v‖) := mul_le_mul_of_nonneg_right s (by positivity)
      _ = A * S1 * ‖v‖ * Ss d u := by ring
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg K0 v0)).mpr fun j => ?_
  set i := j.castSucc with hi
  have h : DF d u v j = io m (DW d u v) i - cc d u i * Lm d u v := by simp [DF, cc, hi]
  rw [Real.norm_eq_abs, h, io_DW H.pos hu, zD_apply]
  have a : |be d u i * (io m v i + d i * Lm d u v)| ≤ A * ‖v‖ + A * S1 * ‖v‖ := by
    rw [abs_mul, abs_of_pos (bp i)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (be_le H.pos hu i)).trans
      ((abs_add_le _ _).trans (add_le_add (io_bound v i) ?_))
    rw [abs_mul, abs_of_pos (H.pos i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (d_le_one H i)).trans hL
  have b : |cc d u i * Lm d u v| ≤ A * (A * S1 * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul (cc_bound H hu i) hL (abs_nonneg _) A0
  refine (abs_sub _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
  simp only [hK]; ring

lemma exp_t_le (H : Data μ d Cs) {t : ℝ} (ht : t ∈ I01) (x : α) (j : Fin (m+1)) :
    exp (t * Cs j x / d j) ≤ rho d Cs x := by
  have one : exp (t * Cs j x / d j) ≤ 1 + exp (Cs j x / d j) := by
    rw [mul_div_assoc]
    rcases le_total (Cs j x / d j) 0 with hh | hh
    · have : exp (t * (Cs j x / d j)) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hh)
      linarith [exp_pos (Cs j x / d j)]
    · have : exp (t * (Cs j x / d j)) ≤ exp (Cs j x / d j) :=
        exp_le_exp.mpr (mul_le_of_le_one_left hh ht.2)
      linarith
  exact one.trans (Finset.single_le_sum (f := fun j => 1 + exp (Cs j x / d j))
    (fun i _ => by positivity) (Finset.mem_univ j))

/-- Two-sided estimate of `-Λ` in terms of the endowments. -/
lemma lam_est (H : Data μ d Cs) (t : ℝ) (y : V m) (x : α) :
    (∀ j, io m y j / d j + t * Cs j x / d j
        - (∑ i, |cst d i / d i| + ∑ i, (m:ℝ) / d i + |log m|) ≤ -lam d (st d Cs t y x)) ∧
    (∃ j, -lam d (st d Cs t y x) ≤ io m y j / d j + t * Cs j x / d j
        + (∑ i, |cst d i / d i| - log (m / (m+1)))) := by
  set u := st d Cs t y x with hu
  have uT : u ∈ T m := st_mem H t y x
  have mpos : (0:ℝ) < m := by exact_mod_cast H.two
  have eq_log : ∀ i, log (wv u i) = io m y i / d i + t * Cs i x / d i + cst d i / d i
      + lam d u - wv u i / d i := by
    intro i
    have h := eqs H t y x i
    rw [← hu] at h
    have := (H.pos i).ne'
    apply mul_left_cancel₀ this
    have h' : d i * log (wv u i) = io m y i + t * Cs i x + cst d i + d i * lam d u - wv u i := by
      linarith
    rw [h']; field_simp
  have c_le : ∀ i, |cst d i / d i| ≤ ∑ i, |cst d i / d i| := fun i =>
    Finset.single_le_sum (f := fun i => |cst d i / d i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have wle : ∀ i, wv u i ≤ m := fun i => by
    rw [← wv_sum u]
    exact Finset.single_le_sum (fun j _ => (uT j).le) (Finset.mem_univ i)
  refine ⟨fun j => ?_, ?_⟩
  · have h := eq_log j
    have a : log (wv u j) ≤ |log m| := (log_le_log (uT j) (wle j)).trans (le_abs_self _)
    have b : wv u j / d j ≤ ∑ i, (m:ℝ) / d i :=
      (div_le_div_of_nonneg_right (wle j) (H.pos j).le).trans
        (Finset.single_le_sum (f := fun i => (m:ℝ) / d i)
          (fun i _ => div_nonneg mpos.le (H.pos i).le) (Finset.mem_univ j))
    have c := (abs_le.mp (c_le j)).1
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, (m:ℝ)/(m+1) ≤ wv u j := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, wv u i < ∑ _i : Fin (m+1), (m:ℝ)/(m+1) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcon i
      rw [wv_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e : ((m+1 : ℕ) : ℝ) * ((m:ℝ)/(m+1)) = m := by
        push_cast; field_simp
      linarith
    refine ⟨j, ?_⟩
    have h := eq_log j
    have a : log ((m:ℝ)/(m+1)) ≤ log (wv u j) := log_le_log (by positivity) hj
    have b : 0 ≤ wv u j / d j := div_nonneg (uT j).le (H.pos j).le
    have c := (abs_le.mp (c_le j)).2
    linarith

lemma ee_le (H : Data μ d Cs) (r : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ I01, ∀ y : V m, ‖y‖ ≤ r → ∀ x, ee d Cs t y x ≤ K * rho d Cs x := by
  set C := ∑ i, |cst d i / d i| - log (m / (m+1)) with hC
  set K := ∑ j, exp ((m+1) * r / d j + C) with hK
  refine ⟨K, Finset.sum_nonneg fun j _ => (exp_pos _).le, fun t ht y hy x => ?_⟩
  obtain ⟨j, hj⟩ := (lam_est H t y x).2
  have a : io m y j / d j ≤ (m+1) * r / d j := by
    refine div_le_div_of_nonneg_right ?_ (H.pos j).le
    exact (le_abs_self _).trans ((io_bound y j).trans
      (mul_le_mul_of_nonneg_left hy (by positivity)))
  calc ee d Cs t y x ≤ exp (((m+1) * r / d j + C) + t * Cs j x / d j) :=
        exp_le_exp.mpr (by rw [← hC] at hj; linarith)
    _ = exp ((m+1) * r / d j + C) * exp (t * Cs j x / d j) := exp_add _ _
    _ ≤ K * rho d Cs x := mul_le_mul
        (Finset.single_le_sum (f := fun j => exp ((m+1) * r / d j + C))
          (fun _ _ => (exp_pos _).le) (Finset.mem_univ j))
        (exp_t_le H ht x j) (exp_pos _).le (Finset.sum_nonneg fun _ _ => (exp_pos _).le)

lemma int_Fn [IsProbabilityMeasure μ] (H : Data μ d Cs) {t : ℝ} (ht : t ∈ I01) (y : V m) :
    Integrable (Fn d Cs t y) μ := by
  obtain ⟨K, K0, hK⟩ := ee_le H ‖y‖
  obtain ⟨_, _, hD⟩ := bounds_DF H
  refine Integrable.mono' ((rho_int H).const_mul (K * (m+1))) ?_
    (Eventually.of_forall fun x => ?_)
  · have c : Continuous fun u : V m => pr m (cc d u) := by
      refine (pr m).continuous.comp (continuous_pi fun i => ?_)
      exact (cont_wv i).sub continuous_const
    exact (meas_ee H t y).aestronglyMeasurable.smul
      (c.stronglyMeasurable.comp_measurable (meas_st H t y)).aestronglyMeasurable
  · have e0 : 0 < ee d Cs t y x := exp_pos _
    unfold Fn
    rw [norm_smul, Real.norm_of_nonneg e0.le]
    have := mul_le_mul (hK t ht y le_rfl x) (hD _ (st_mem H t y x)).2 (norm_nonneg _)
      (mul_nonneg K0 (rho_pos x).le)
    linarith

lemma int_dFn [IsProbabilityMeasure μ] (H : Data μ d Cs) {t : ℝ} (ht : t ∈ I01) (y : V m) :
    Integrable (dFn d Cs t y) μ := by
  obtain ⟨K, K0, hK⟩ := ee_le H ‖y‖
  obtain ⟨B, B0, hD⟩ := bounds_DF H
  refine Integrable.mono' ((rho_int H).const_mul (K * B)) ?_ (Eventually.of_forall fun x => ?_)
  · exact (meas_ee H t y).aestronglyMeasurable.smul (meas_DF H t y)
  · have e0 : 0 < ee d Cs t y x := exp_pos _
    unfold dFn
    rw [norm_smul, Real.norm_of_nonneg e0.le]
    have := mul_le_mul (hK t ht y le_rfl x) (hD _ (st_mem H t y x)).1 (norm_nonneg _)
      (mul_nonneg K0 (rho_pos x).le)
    linarith

lemma cont_ee (H : Data μ d Cs) (x : α) : Continuous fun v : ℝ × V m => ee d Cs v.1 v.2 x :=
  continuous_exp.comp (contOn_lam.comp_continuous (cont_st H x) fun _ => st_mem H _ _ x).neg

lemma cont_GG [IsProbabilityMeasure μ] (H : Data μ d Cs) : Continuous (GG μ d Cs) := by
  refine continuous_iff_continuousAt.mpr fun v0 => ?_
  obtain ⟨K, K0, hK⟩ := ee_le H (‖v0.2‖ + 1)
  obtain ⟨_, _, hD⟩ := bounds_DF H
  have near : ∀ᶠ v : I01 × V m in 𝓝 v0, ‖v.2‖ ≤ ‖v0.2‖ + 1 :=
    ((continuous_snd.norm.tendsto v0).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  refine continuousAt_of_dominated (bound := fun x => K * (m+1) * rho d Cs x)
    (Eventually.of_forall fun v => (int_Fn H v.1.2 v.2).aestronglyMeasurable) ?_
    ((rho_int H).const_mul _) (Eventually.of_forall fun x => ?_)
  · filter_upwards [near] with v hv
    refine Eventually.of_forall fun x => ?_
    have e0 : 0 < ee d Cs v.1 v.2 x := exp_pos _
    unfold Fn
    rw [norm_smul, Real.norm_of_nonneg e0.le]
    have := mul_le_mul (hK _ v.1.2 v.2 hv x) (hD _ (st_mem H v.1 v.2 x)).2 (norm_nonneg _)
      (mul_nonneg K0 (rho_pos x).le)
    linarith
  · have c2 : Continuous fun v : ℝ × V m => cc d (st d Cs v.1 v.2 x) :=
      continuous_pi fun i => ((cont_wv i).comp (cont_st H x)).sub continuous_const
    have c3 : Continuous fun v : ℝ × V m => pr m (cc d (st d Cs v.1 v.2 x)) :=
      (pr m).continuous.comp c2
    have c : Continuous fun v : ℝ × V m => Fn d Cs v.1 v.2 x := (cont_ee H x).smul c3
    exact (c.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousAt

lemma cont_dGG [IsProbabilityMeasure μ] (H : Data μ d Cs) : Continuous (dGG μ d Cs) := by
  refine continuous_iff_continuousAt.mpr fun v0 => ?_
  obtain ⟨K, K0, hK⟩ := ee_le H (‖v0.2‖ + 1)
  obtain ⟨B, B0, hD⟩ := bounds_DF H
  have near : ∀ᶠ v : I01 × V m in 𝓝 v0, ‖v.2‖ ≤ ‖v0.2‖ + 1 :=
    ((continuous_snd.norm.tendsto v0).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  refine continuousAt_of_dominated (bound := fun x => K * B * rho d Cs x)
    (Eventually.of_forall fun v => (int_dFn H v.1.2 v.2).aestronglyMeasurable) ?_
    ((rho_int H).const_mul _) (Eventually.of_forall fun x => ?_)
  · filter_upwards [near] with v hv
    refine Eventually.of_forall fun x => ?_
    have e0 : 0 < ee d Cs v.1 v.2 x := exp_pos _
    unfold dFn
    rw [norm_smul, Real.norm_of_nonneg e0.le]
    have := mul_le_mul (hK _ v.1.2 v.2 hv x) (hD _ (st_mem H v.1 v.2 x)).1 (norm_nonneg _)
      (mul_nonneg K0 (rho_pos x).le)
    linarith
  · have c : Continuous fun v : ℝ × V m => dFn d Cs v.1 v.2 x :=
      (cont_ee H x).smul ((contOn_DF H).comp_continuous (cont_st H x) fun _ => st_mem H _ _ x)
    exact (c.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousAt

lemma hasF_abs (H : Data μ d Cs) (f : V m → V m) (y : V m) (hT : f y ∈ T m)
    (hw : HasFDerivAt f (DW d (f y)) y) :
    HasFDerivAt (fun z => exp (-lam d (f z)) • pr m (cc d (f z)))
      (exp (-lam d (f y)) • DF d (f y)) y := by
  have hl : HasFDerivAt (fun z => lam d (f z)) (Lm d (f y)) y := by
    have := (hasStrict_lam (d := d) hT).hasFDerivAt.comp y hw
    have e : (lamD d (f y)).comp (DW d (f y)) = Lm d (f y) :=
      ContinuousLinearMap.ext fun v => (lamD_DW H.pos H.sum hT v).1
    rwa [e] at this
  have he : HasFDerivAt (fun z => exp (-lam d (f z))) (exp (-lam d (f y)) • -Lm d (f y)) y :=
    hl.neg.exp
  have hc : HasFDerivAt (fun z => pr m (cc d (f z)))
      ((pr m).comp (ContinuousLinearMap.pi fun i => (gi i).comp (DW d (f y)))) y := by
    have h : HasFDerivAt (fun z => cc d (f z))
        (ContinuousLinearMap.pi fun i => (gi i).comp (DW d (f y))) y := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      exact (((hasStrict_wv i (f y)).hasFDerivAt).comp y hw).sub_const _
    exact (pr m).hasFDerivAt.comp y h
  refine (he.smul hc).congr_fderiv (ContinuousLinearMap.ext fun v => funext fun j => ?_)
  simp [DF, cc]
  ring

lemma hasF_Fn (H : Data μ d Cs) (t : ℝ) (x : α) (y : V m) :
    HasFDerivAt (fun y => Fn d Cs t y x) (dFn d Cs t y x) y := by
  set a : V m := t • pr m (fun i => Cs i x) + pr m (cst d) with ha
  have e : ∀ z : V m, st d Cs t z x = W d (z + a) := fun z => by
    have : bm d Cs t z x = z + a := by rw [ha]; unfold bm; rw [add_assoc]
    unfold st; rw [this]
  have hw : HasFDerivAt (fun z => W d (z + a)) (DW d (W d (y + a))) y := by
    have hb : HasFDerivAt (fun z : V m => z + a) (ContinuousLinearMap.id ℝ (V m)) y :=
      (hasFDerivAt_id y).add_const a
    have := (hasStrict_W H.two H.pos H.sum (y + a)).hasFDerivAt.comp y hb
    rwa [ContinuousLinearMap.comp_id] at this
  have h := hasF_abs H (fun z => W d (z + a)) y (W_spec H.two H.pos H.sum _).1 hw
  unfold Fn dFn ee
  simp only [e]
  exact h

lemma hasF_GG [IsProbabilityMeasure μ] (H : Data μ d Cs) (t : I01) (y0 : V m) :
    HasFDerivAt (fun y => GG μ d Cs (t, y)) (dGG μ d Cs (t, y0)) y0 := by
  obtain ⟨K, K0, hK⟩ := ee_le H (‖y0‖ + 1)
  obtain ⟨B, B0, hD⟩ := bounds_DF H
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun x => K * B * rho d Cs x)
    (F' := fun y x => dFn d Cs t y x) (Metric.ball_mem_nhds y0 one_pos)
    (Eventually.of_forall fun y => (int_Fn H t.2 y).aestronglyMeasurable)
    (int_Fn H t.2 y0) (int_dFn H t.2 y0).aestronglyMeasurable
    (Eventually.of_forall fun x y hy => ?_) ((rho_int H).const_mul _)
    (Eventually.of_forall fun x y _ => hasF_Fn H t x y)
  have hy' : ‖y‖ ≤ ‖y0‖ + 1 := by
    have h := mem_ball_iff_norm.mp hy
    linarith [norm_le_norm_add_norm_sub' y y0]
  have e0 : 0 < ee d Cs t y x := exp_pos _
  unfold dFn
  rw [norm_smul, Real.norm_of_nonneg e0.le]
  have := mul_le_mul (hK _ t.2 y hy' x) (hD _ (st_mem H t y x)).1 (norm_nonneg _)
    (mul_nonneg K0 (rho_pos x).le)
  linarith

lemma int_ee [IsProbabilityMeasure μ] (H : Data μ d Cs) {t : ℝ} (ht : t ∈ I01) (y : V m) :
    Integrable (ee d Cs t y) μ := by
  obtain ⟨K, K0, hK⟩ := ee_le H ‖y‖
  refine Integrable.mono' ((rho_int H).const_mul K) (meas_ee H t y).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ ee d Cs t y x from (exp_pos _).le)]
  exact hK t ht y le_rfl x

lemma int_eec [IsProbabilityMeasure μ] (H : Data μ d Cs) {t : ℝ} (ht : t ∈ I01) (y : V m)
    (i : Fin (m+1)) : Integrable (fun x => ee d Cs t y x * cc d (st d Cs t y x) i) μ := by
  refine Integrable.mono' ((int_ee H ht y).const_mul (m+1))
    ((meas_ee H t y).mul (((cont_wv i).measurable.comp (meas_st H t y)).sub_const _)
      ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have e0 : 0 < ee d Cs t y x := exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos e0, mul_comm]
  exact mul_le_mul_of_nonneg_right (cc_bound H (st_mem H t y x) i) e0.le

/-- A vector identity: if the first `m` integrals vanish and the sum is zero, all vanish. -/
lemma all_zero (f : Fin (m+1) → α → ℝ) (hi : ∀ i, Integrable (f i) μ) (hs : ∀ x, ∑ i, f i x = 0)
    (h : ∀ j : Fin m, ∫ x, f j.castSucc x ∂μ = 0) : ∀ i, ∫ x, f i x ∂μ = 0 := by
  have tot : ∑ i, ∫ x, f i x ∂μ = 0 := by
    rw [← integral_finsetSum _ fun i _ => hi i]; simp [hs]
  rw [Fin.sum_univ_castSucc] at tot
  simp only [h, Finset.sum_const_zero, zero_add] at tot
  intro i
  exact Fin.lastCases tot h i

lemma zero_comp [IsProbabilityMeasure μ] (H : Data μ d Cs) (t : I01) (y : V m)
    (hz : GG μ d Cs (t, y) = 0) (i : Fin (m+1)) :
    ∫ x, ee d Cs t y x * cc d (st d Cs t y x) i ∂μ = 0 := by
  refine all_zero (fun i x => ee d Cs t y x * cc d (st d Cs t y x) i) (int_eec H t.2 y)
    (fun x => by rw [← Finset.mul_sum, cc_sum H, mul_zero]) (fun j => ?_) i
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).integral_comp_comm
    (int_Fn H t.2 y)
  exact this.trans (congrFun hz j)

lemma nondeg [IsProbabilityMeasure μ] (hpd : PD m d) (H : Data μ d Cs) (t : I01) (y : V m)
    (hz : GG μ d Cs (t, y) = 0) : Function.Injective (dGG μ d Cs (t, y)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  set g : Full m := io m v with hg
  have g0 : g ≠ 0 := fun h => hv0 (by rw [← pr_io v, ← hg, h, map_zero])
  set f : Fin (m+1) → α → ℝ := fun i x => ee d Cs t y x *
    (zD d (st d Cs t y x) v i - cc d (st d Cs t y x) i * Lm d (st d Cs t y x) v) with hf
  have dint := int_dFn H t.2 y
  have api : Integrable (fun x => dFn d Cs t y x v) μ := dint.apply_continuousLinearMap _
  have ap : ∫ x, dFn d Cs t y x v ∂μ = 0 := by
    rw [← ContinuousLinearMap.integral_apply dint]; exact hv
  have comp : ∀ (j : Fin m) x, dFn d Cs t y x v j = f j.castSucc x := by
    intro j x
    have h : DF d (st d Cs t y x) v j = io m (DW d (st d Cs t y x) v) j.castSucc
        - cc d (st d Cs t y x) j.castSucc * Lm d (st d Cs t y x) v := by simp [DF, cc]
    show ee d Cs t y x * DF d (st d Cs t y x) v j = _
    rw [h, io_DW H.pos (st_mem H t y x)]
  have fs : ∀ x, ∑ i, f i x = 0 := by
    intro x
    simp only [hf]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, zD_sum H.pos (st_mem H t y x), ← Finset.sum_mul,
      cc_sum H, zero_mul, sub_zero, mul_zero]
  have fi : ∀ i, Integrable (f i) μ := by
    have first : ∀ j : Fin m, Integrable (f j.castSucc) μ := fun j => by
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).integrable_comp api
      exact this.congr (Eventually.of_forall fun x => comp j x)
    intro i
    refine Fin.lastCases ?_ first i
    have e : f (Fin.last m) = fun x => -∑ j : Fin m, f j.castSucc x := by
      funext x
      have := fs x
      rw [Fin.sum_univ_castSucc] at this
      linarith
    rw [e]
    exact (integrable_finsetSum _ fun j _ => first j).neg
  have first0 : ∀ j : Fin m, ∫ x, f j.castSucc x ∂μ = 0 := by
    intro j
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).integral_comp_comm api
    rw [ap] at this
    rw [← integral_congr_ae (Eventually.of_forall fun x => comp j x)]
    exact this
  have zero := all_zero f fi fs first0
  set F : α → ℝ := fun x => ∑ i, g i * f i x with hF
  have Fi : Integrable F μ := integrable_finsetSum _ fun i _ => (fi i).const_mul _
  have F0 : ∫ x, F x ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => (fi i).const_mul _]
    simp [integral_const_mul, zero]
  have Fpos : ∀ x, 0 < F x := by
    intro x
    set u := st d Cs t y x with hu
    have uT : u ∈ T m := st_mem H t y x
    have p := hpd (wv u) g uT (wv_sum u) (io_sum v) g0
    have e : F x = ee d Cs t y x * ∑ i, g i * (zD d u v i - cc d u i * Lm d u v) := by
      simp only [hF, hf, ← hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have eL : Lm d u v = -(∑ j, wv u j / (wv u j + d j) * g j)
        / ∑ j, d j * (wv u j / (wv u j + d j)) := Lm_apply u v
    rw [e]
    refine mul_pos (exp_pos _) ?_
    simp only [zD_apply, eL, ← hg]
    exact p
  have : 0 < ∫ x, F x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (Fpos x).le) Fi]
    have : Function.support F = univ := by
      ext x; simp [(Fpos x).ne']
    rw [this]; simp
  linarith

/-! ## A priori bound -/

lemma bound [IsProbabilityMeasure μ] (H : Data μ d Cs) :
    ∃ R, ∀ t : I01, ∀ y : V m, GG μ d Cs (t, y) = 0 → ‖y‖ ≤ R := by
  have mpos : (0:ℝ) < m := by exact_mod_cast H.two
  set A : ℕ → Set α := fun n => {x | ∀ i, |Cs i x / d i| ≤ n} with hA
  have Am : ∀ n, MeasurableSet (A n) := by
    intro n
    have e : A n = ⋂ i, {x | |Cs i x / d i| ≤ n} := by ext; simp [hA]
    rw [e]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (continuous_abs.measurable.comp ((H.meas i).div_const _)) measurable_const
  have tail : ∀ f : α → ℝ, Integrable f μ → Tendsto (fun n => ∫ x in (A n)ᶜ, f x ∂μ) atTop (𝓝 0) := by
    intro f hf
    have h : Tendsto (fun n => ∫ x, (A n)ᶜ.indicator f x ∂μ) atTop (𝓝 (∫ _, (0:ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => (hf.indicator (Am n).compl).aestronglyMeasurable) hf.norm
        (fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
        (Eventually.of_forall fun x => ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (∑ i, |Cs i x / d i|)
      filter_upwards [eventually_ge_atTop k] with n hn
      have : x ∈ A n := by
        intro i
        have h1 : |Cs i x / d i| ≤ ∑ i, |Cs i x / d i| :=
          Finset.single_le_sum (f := fun i => |Cs i x / d i|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
        have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [indicator_of_notMem (by simpa using this)]
    simp only [integral_zero] at h
    exact h.congr fun n => integral_indicator (Am n).compl
  obtain ⟨n0, hn0⟩ : ∃ n0, (1:ℝ)/2 ≤ μ.real (A n0) := by
    have h := (tail (fun _ => 1) (integrable_const 1))
    obtain ⟨n0, hn⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
    refine ⟨n0, ?_⟩
    rw [setIntegral_const, smul_eq_mul, mul_one, probReal_compl_eq_one_sub (Am n0)] at hn
    linarith
  set c := ∑ i, |cst d i / d i| with hc
  set U : ℝ := c - log (m / (m+1)) with hU
  set Lo : ℝ := c + ∑ i, (m:ℝ) / d i + |log m| with hLo
  set K : ℝ := exp U * (2 * exp (n0 + Lo)) with hK
  have small : ∀ i, ∃ n : ℕ, K * ∫ x in (A n)ᶜ, rho d Cs x ∂μ ≤ (1 - d i) / (4 * (m+1)) := by
    intro i
    have h := (tail _ (rho_int H)).const_mul K
    rw [mul_zero] at h
    have := one_sub_pos H i
    obtain ⟨n, hn⟩ := (h.eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < (1 - d i) / (4 * (m+1))))).exists
    exact ⟨n, hn.le⟩
  choose n hn using small
  set Dm : Fin (m+1) → ℝ := fun i => 2 * n i + c + Lo - log ((1 - d i) / 2) with hDm
  set R := ∑ i, |Dm i| with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Dm_le : ∀ i, Dm i ≤ R := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |Dm i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨R, fun t v hz => ?_⟩
  set zz : Full m := io m v with hzz
  set y : Full m := fun i => zz i / d i with hy
  obtain ⟨top, -, htop⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have ym : ∀ j, y j ≤ y top := fun j => htop j (Finset.mem_univ _)
  set e := ee d Cs t v with he
  have c_le : ∀ i, |cst d i / d i| ≤ c := fun i =>
    Finset.single_le_sum (f := fun i => |cst d i / d i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have tC : ∀ i x (k : ℕ), x ∈ A k → |t.1 * Cs i x / d i| ≤ k := by
    intro i x k hx
    rw [mul_div_assoc, abs_mul, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hx i)
  have lower : ∀ j x, y j + t.1 * Cs j x / d j - Lo ≤ -lam d (st d Cs t v x) := fun j x =>
    (lam_est H t v x).1 j
  have upper : ∀ x, e x ≤ exp U * exp (y top) * rho d Cs x := by
    intro x
    obtain ⟨j, hj⟩ := (lam_est H t v x).2
    have lo : -lam d (st d Cs t v x) ≤ U + y top + t.1 * Cs j x / d j := by
      rw [← hc, ← hzz] at hj
      have := ym j
      simp only [hy] at this ⊢
      linarith
    calc e x ≤ exp (U + y top + t.1 * Cs j x / d j) := exp_le_exp.mpr lo
      _ = exp U * exp (y top) * exp (t.1 * Cs j x / d j) := by rw [exp_add, exp_add]
      _ ≤ exp U * exp (y top) * rho d Cs x :=
          mul_le_mul_of_nonneg_left (exp_t_le H t.2 x j) (by positivity)
  have ei : Integrable e μ := int_ee H t.2 v
  set N := ∫ x, e x ∂μ with hN
  have Nlow : exp (y top - (n0 + Lo)) * (1/2) ≤ N := by
    have h1 : exp (y top - (n0 + Lo)) * μ.real (A n0) ≤ ∫ x in A n0, e x ∂μ := by
      have h := setIntegral_mono_on (μ := μ) (s := A n0)
        (f := fun _ => exp (y top - (n0 + Lo))) (g := e)
        (integrableOn_const (measure_ne_top _ _)) ei.integrableOn (Am n0) (fun x hx => by
          refine exp_le_exp.mpr ?_
          have := (abs_le.mp (tC top x n0 hx)).1
          linarith [lower top x])
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
    have h2 : ∫ x in A n0, e x ∂μ ≤ N :=
      setIntegral_le_integral ei (Eventually.of_forall fun x => (exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left hn0 (exp_pos _).le).trans (h1.trans h2)
  have Npos : 0 < N := lt_of_lt_of_le (by positivity) Nlow
  have gap : ∀ i, y top - y i ≤ Dm i := by
    intro i
    by_contra hcon
    rw [not_le] at hcon
    have d1 := one_sub_pos H i
    have hbig : ∀ x ∈ A (n i), cc d (st d Cs t v x) i ≤ -((1 - d i) / 2) := by
      intro x hx
      set u := st d Cs t v x with hu
      have uT : u ∈ T m := st_mem H t v x
      have h := eqs H t v x i
      rw [← hu, ← hzz] at h
      have hl : log (wv u i) = y i + t.1 * Cs i x / d i + cst d i / d i + lam d u - wv u i / d i := by
        have := (H.pos i).ne'
        apply mul_left_cancel₀ this
        have h' : d i * log (wv u i) = zz i + t.1 * Cs i x + cst d i + d i * lam d u - wv u i := by
          linarith
        rw [h']; simp only [hy]; field_simp
      have b : 0 ≤ wv u i / d i := div_nonneg (uT i).le (H.pos i).le
      have ci := (abs_le.mp (c_le i)).2
      have ti := (abs_le.mp (tC i x _ hx)).2
      have tt := (abs_le.mp (tC top x _ hx)).1
      have lt := lower top x
      rw [← hu] at lt
      have l : log (wv u i) ≤ log ((1 - d i) / 2) := by
        simp only [hDm] at hcon
        linarith
      have := (log_le_log_iff (uT i) (by positivity)).mp l
      unfold cc; linarith
    have h0 := zero_comp H t v hz i
    rw [← he] at h0
    have ii : Integrable (fun x => e x * cc d (st d Cs t v x) i) μ := int_eec H t.2 v i
    have pw : ∀ x, e x * cc d (st d Cs t v x) i
        ≤ -((1 - d i) / 2) * e x + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x := by
      intro x
      have ex0 : 0 < e x := exp_pos _
      by_cases hx : x ∈ A (n i)
      · rw [indicator_of_notMem (by simpa using hx), add_zero, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbig x hx) ex0.le
      · rw [indicator_of_mem (by simpa using hx)]
        have a := (abs_le.mp (cc_bound H (st_mem H t v x) i)).2
        have := mul_le_mul_of_nonneg_left a ex0.le
        have : (1 - d i) / 2 ≤ (m:ℝ) + 1 := by
          have := H.pos i; linarith
        have := mul_le_mul_of_nonneg_left this ex0.le
        linarith
    have i2 : Integrable ((A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x)) μ :=
      (ei.const_mul _).indicator (Am _).compl
    have i1 : Integrable (fun x => -((1 - d i) / 2) * e x) μ := ei.const_mul _
    have h1 := integral_mono (μ := μ) (g := fun x => -((1 - d i) / 2) * e x
      + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x) ii (i1.add i2) pw
    have h2 : ∫ x, (-((1 - d i) / 2) * e x
          + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x) ∂μ
        = -((1 - d i) / 2) * N + (2 * ((m:ℝ)+1)) * ∫ x in (A (n i))ᶜ, e x ∂μ := by
      rw [integral_add i1 i2, integral_const_mul, integral_indicator (Am _).compl,
        integral_const_mul]
    have h3 : ∫ x in (A (n i))ᶜ, e x ∂μ
        ≤ exp U * exp (y top) * ∫ x in (A (n i))ᶜ, rho d Cs x ∂μ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on ei.integrableOn ((rho_int H).const_mul _).integrableOn
        (Am _).compl fun x _ => upper x
    have h4 : exp U * exp (y top) * ∫ x in (A (n i))ᶜ, rho d Cs x ∂μ
        ≤ N * ((1 - d i) / (4 * (m+1))) := by
      have eK : exp U * exp (y top) = (exp (y top - (n0 + Lo)) * (1/2)) * K := by
        have : exp (y top) = exp (y top - (n0 + Lo)) * exp (n0 + Lo) := by
          rw [← exp_add]; congr 1; ring
        rw [this, hK]; ring
      rw [eK, mul_assoc]
      have r0 : 0 ≤ K * ∫ x in (A (n i))ᶜ, rho d Cs x ∂μ :=
        mul_nonneg (by positivity) (integral_nonneg fun x => (rho_pos x).le)
      exact mul_le_mul Nlow (hn i) r0 Npos.le
    have h5 : (2 * ((m:ℝ)+1)) * ∫ x in (A (n i))ᶜ, e x ∂μ ≤ N * ((1 - d i) / 2) := by
      have := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity : (0:ℝ) ≤ 2 * ((m:ℝ)+1))
      have e2 : (2 * ((m:ℝ)+1)) * (N * ((1 - d i) / (4 * (m+1)))) = N * ((1 - d i) / 2) := by
        field_simp
        ring
      linarith
    rw [h0, h2] at h1
    -- strict: on the bounded set there is room to spare
    have hbig' : ∀ x ∈ A (n i), cc d (st d Cs t v x) i < -((1 - d i) / 2) := by
      intro x hx
      set u := st d Cs t v x with hu
      have uT : u ∈ T m := st_mem H t v x
      have h := eqs H t v x i
      rw [← hu, ← hzz] at h
      have hl : log (wv u i) = y i + t.1 * Cs i x / d i + cst d i / d i + lam d u - wv u i / d i := by
        have := (H.pos i).ne'
        apply mul_left_cancel₀ this
        have h' : d i * log (wv u i) = zz i + t.1 * Cs i x + cst d i + d i * lam d u - wv u i := by
          linarith
        rw [h']; simp only [hy]; field_simp
      have b : 0 ≤ wv u i / d i := div_nonneg (uT i).le (H.pos i).le
      have ci := (abs_le.mp (c_le i)).2
      have ti := (abs_le.mp (tC i x _ hx)).2
      have tt := (abs_le.mp (tC top x _ hx)).1
      have lt := lower top x
      rw [← hu] at lt
      have l : log (wv u i) < log ((1 - d i) / 2) := by
        simp only [hDm] at hcon
        linarith
      have := (log_lt_log_iff (uT i) (by positivity)).mp l
      unfold cc; linarith
    have diffpos : 0 < ∫ x, ((-((1 - d i) / 2) * e x
        + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x)
        - e x * cc d (st d Cs t v x) i) ∂μ := by
      have int : Integrable (fun x => (-((1 - d i) / 2) * e x
          + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x)
          - e x * cc d (st d Cs t v x) i) μ := (i1.add i2).sub ii
      rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (pw x)) int]
      have sub : A n0 ∩ A (n i) ⊆ Function.support (fun x => (-((1 - d i) / 2) * e x
          + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x)
          - e x * cc d (st d Cs t v x) i) := by
        intro x hx
        have ex0 : 0 < e x := exp_pos _
        rw [Function.mem_support, indicator_of_notMem (by simpa using hx.2), add_zero]
        have := mul_lt_mul_of_pos_left (hbig' x hx.2) ex0
        exact ne_of_gt (by linarith)
      refine lt_of_lt_of_le ?_ (measure_mono sub)
      -- `A k` is increasing, so the intersection is the smaller of the two
      have mono : ∀ a b : ℕ, a ≤ b → A a ⊆ A b := fun a b h x hx j =>
        (hx j).trans (by exact_mod_cast h)
      have An0 : 0 < μ (A n0) := by
        refine pos_iff_ne_zero.mpr fun h => ?_
        rw [measureReal_def, h] at hn0
        simp at hn0
        linarith
      rcases le_total n0 (n i) with h | h
      · rwa [inter_eq_left.mpr (mono _ _ h)]
      · rw [inter_eq_right.mpr (mono _ _ h)]
        refine pos_iff_ne_zero.mpr fun hz0 => ?_
        -- if `A (n i)` were null, `∫ e` over its complement would be `N`
        have full : ∫ x in (A (n i))ᶜ, e x ∂μ = N := by
          have := integral_add_compl (Am (n i)) ei
          rw [setIntegral_measure_zero _ hz0, zero_add] at this
          exact this
        rw [full] at h5
        have := H.pos i
        have : (1 - d i) / 2 < 2 * ((m:ℝ)+1) := by linarith
        have := mul_lt_mul_of_pos_left this Npos
        linarith
    have e4 : ∫ x, ((-((1 - d i) / 2) * e x
        + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x)
        - e x * cc d (st d Cs t v x) i) ∂μ
      = (∫ x, (-((1 - d i) / 2) * e x
          + (A (n i))ᶜ.indicator (fun x => (2 * ((m:ℝ)+1)) * e x) x) ∂μ)
        - ∫ x, e x * cc d (st d Cs t v x) i ∂μ := integral_sub (i1.add i2) ii
    rw [e4, h2, h0] at diffpos
    have e3 : -((1 - d i) / 2) * N = -(N * ((1 - d i) / 2)) := by ring
    linarith
  have zs : ∑ i, d i * y i = 0 := by
    have : ∀ i, d i * y i = zz i := fun i => mul_div_cancel₀ _ (H.pos i).ne'
    simp only [this]; exact io_sum v
  have top0 : 0 ≤ y top := by
    have h : ∑ i, d i * y i ≤ ∑ i, d i * y top :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ym i) (H.pos i).le
    rw [zs, ← Finset.sum_mul, H.sum, one_mul] at h
    exact h
  have topR : y top ≤ R := by
    by_contra hcon
    rw [not_le] at hcon
    have pos : ∀ i, 0 < y i := fun i => by linarith [gap i, Dm_le i]
    have : 0 < ∑ i, d i * y i :=
      Finset.sum_pos (fun i _ => mul_pos (H.pos i) (pos i)) Finset.univ_nonempty
    linarith
  have yb : ∀ i, |y i| ≤ R := by
    intro i
    rw [abs_le]
    exact ⟨by linarith [gap i, Dm_le i], (ym i).trans topR⟩
  refine (pi_norm_le_iff_of_nonneg R0).mpr fun j => ?_
  have e' : v j = d j.castSucc * y j.castSucc := by
    have : d j.castSucc * y j.castSucc = zz j.castSucc := mul_div_cancel₀ _ (H.pos _).ne'
    rw [this, hzz, io_cast]
  rw [Real.norm_eq_abs, e', abs_mul, abs_of_pos (H.pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d_le_one H _)).trans (yb _)

/-! ## Local structure and continuation -/

lemma local_structure [IsProbabilityMeasure μ] (hpd : PD m d) (H : Data μ d Cs) (t0 : I01)
    (z0 : V m) (h0 : GG μ d Cs (t0, z0) = 0) (U : Set (V m)) (hU : U ∈ 𝓝 z0) :
    ∃ r > 0, Metric.closedBall z0 r ⊆ U ∧
      ∀ᶠ t in 𝓝 t0, InjOn (fun z => GG μ d Cs (t, z)) (Metric.closedBall z0 r) ∧
        ∃ z ∈ Metric.closedBall z0 r, GG μ d Cs (t, z) = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, H.two⟩⟩
  set e : V m ≃L[ℝ] V m := (LinearEquiv.ofInjectiveEndo (dGG μ d Cs (t0, z0)).toLinearMap
    (nondeg hpd H t0 z0 h0)).toContinuousLinearEquiv with he
  have hee : (e : V m →L[ℝ] V m) = dGG μ d Cs (t0, z0) := by
    apply ContinuousLinearMap.ext; intro u; rfl
  set N : NNReal := ‖(e.symm : V m →L[ℝ] V m)‖₊ with hN
  have Npos : 0 < N := by
    refine lt_of_le_of_ne (zero_le) fun h => ?_
    have h' : (e.symm : V m →L[ℝ] V m) = 0 := by
      rw [← nnnorm_eq_zero]; exact h.symm
    have : e.symm (fun _ => (1:ℝ)) = 0 := by
      have := congrArg (fun L : V m →L[ℝ] V m => L (fun _ => (1:ℝ))) h'
      simpa using this
    have := congrArg e this
    rw [e.apply_symm_apply, map_zero] at this
    exact one_ne_zero (congrFun this ⟨0, H.two⟩)
  set c : NNReal := N⁻¹ / 2 with hc
  have cpos : 0 < c := by positivity
  have clt : c < N⁻¹ := NNReal.half_lt_self (inv_ne_zero Npos.ne')
  have close : ∀ᶠ v in 𝓝 (t0, z0), ‖dGG μ d Cs v - (e : V m →L[ℝ] V m)‖ < c := by
    have c1 : Continuous fun v => ‖dGG μ d Cs v - (e : V m →L[ℝ] V m)‖ :=
      ((cont_dGG H).sub continuous_const).norm
    have h := c1.tendsto (t0, z0)
    have z : ‖dGG μ d Cs (t0, z0) - (e : V m →L[ℝ] V m)‖ = 0 := by rw [hee, sub_self, norm_zero]
    rw [z] at h
    exact h.eventually (gt_mem_nhds (show (0:ℝ) < c by exact_mod_cast cpos))
  rw [nhds_prod_eq, eventually_prod_iff] at close
  obtain ⟨pa, hpa, pb, hpb, hclose⟩ := close
  obtain ⟨r1, r1pos, hr1⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hpb)
  refine ⟨r1, r1pos, fun z hz => (hr1 hz).1, ?_⟩
  set B := Metric.closedBall z0 r1 with hB
  have approx : ∀ t, pa t → ApproximatesLinearOn (fun z => GG μ d Cs (t, z))
      (e : V m →L[ℝ] V m) B c := by
    intro t ht z hz z' hz'
    have := (convex_closedBall z0 r1).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun z => GG μ d Cs (t, z)) (f' := fun z => dGG μ d Cs (t, z))
      (φ := (e : V m →L[ℝ] V m))
      (C := c) (fun u _ => (hasF_GG H t u).hasFDerivWithinAt)
      (fun u hu => (hclose ht (hr1 hu).2).le) hz' hz
    exact this
  have small : ∀ᶠ t in 𝓝 t0, ‖GG μ d Cs (t, z0)‖ < ((N:ℝ)⁻¹ - c) * r1 := by
    have h := ((cont_GG H).comp (continuous_id.prodMk (continuous_const (y := z0)))).norm.tendsto t0
    have z : ‖GG μ d Cs (t0, z0)‖ = 0 := by rw [h0, norm_zero]
    change Tendsto _ (𝓝 t0) (𝓝 ‖GG μ d Cs (t0, z0)‖) at h
    rw [z] at h
    refine h.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr ?_) r1pos))
    exact_mod_cast clt
  filter_upwards [hpa, small] with t ht hs
  have A := approx t ht
  refine ⟨A.injOn (Or.inr clt), ?_⟩
  have surj := A.surjOn_closedBall_of_nonlinearRightInverse
    e.toNonlinearRightInverse r1pos.le (b := z0) Subset.rfl
  have nn : (e.toNonlinearRightInverse.nnNorm) = N := rfl
  rw [nn] at surj
  have mem : (0:V m) ∈ Metric.closedBall (GG μ d Cs (t, z0)) (((N:ℝ)⁻¹ - c) * r1) := by
    rw [Metric.mem_closedBall, dist_zero_left]; exact hs.le
  obtain ⟨z, hz, hz0⟩ := surj mem
  exact ⟨z, hz, hz0⟩

lemma zero_at_zero [IsProbabilityMeasure μ] (H : Data μ d Cs) (z : V m) :
    GG μ d Cs (⟨0, left_mem_Icc.mpr zero_le_one⟩, z) = 0 ↔ z = 0 := by
  set w0 : V m := pr m (fun i => 1 - d i) with hw0
  have s : ∑ i, (1 - d i) = (m:ℝ) := by
    rw [Finset.sum_sub_distrib, H.sum]; simp
  have hw : wv w0 = fun i => 1 - d i := wv_pr s
  have hw0T : w0 ∈ T m := fun i => by rw [hw]; exact one_sub_pos H i
  have hb0 : Psi d w0 = pr m (cst d) := by
    have hl : lam d w0 = kap d := by unfold lam kap; rw [hw]
    unfold Psi
    congr 1
    funext i
    simp only [hfull, hw, hl, cst]
  set a : V m := W d (z + pr m (cst d)) with ha
  have hal : ∀ x : α, st d Cs 0 z x = a := fun x => by
    have : bm d Cs 0 z x = z + pr m (cst d) := by unfold bm; rw [zero_smul, add_zero]
    unfold st; rw [this]
  have hG : GG μ d Cs (⟨0, left_mem_Icc.mpr zero_le_one⟩, z)
      = exp (-lam d a) • pr m (cc d a) := by
    unfold GG Fn ee
    simp only [hal, integral_const, probReal_univ, one_smul]
  have pc : pr m (cc d a) = a - w0 := by
    have : cc d a = wv a - fun i => 1 - d i := rfl
    rw [this, map_sub, pr_wv]
  rw [hG, smul_eq_zero, pc, sub_eq_zero]
  simp only [(exp_pos _).ne', false_or]
  have h1 := (W_spec H.two H.pos H.sum (z + pr m (cst d))).2
  rw [← ha] at h1
  constructor
  · intro h
    rw [h, hb0] at h1
    exact add_eq_right.mp h1.symm
  · rintro rfl
    rw [ha, zero_add, ← hb0, W_Psi H.pos H.sum hw0T]

theorem existsUnique_zero [IsProbabilityMeasure μ] (hpd : PD m d) (H : Data μ d Cs) :
    ∃! z : V m, GG μ d Cs (⟨1, right_mem_Icc.mpr zero_le_one⟩, z) = 0 := by
  set t0 : I01 := ⟨0, left_mem_Icc.mpr zero_le_one⟩ with ht0
  set t1 : I01 := ⟨1, right_mem_Icc.mpr zero_le_one⟩ with ht1
  have hcont := cont_GG (μ := μ) H
  obtain ⟨R, hR⟩ := bound (μ := μ) H
  have I : PreconnectedSpace I01 := Subtype.preconnectedSpace isPreconnected_Icc
  have ball : IsCompact (Metric.closedBall (0 : V m) R) := isCompact_closedBall _ _
  have inball : ∀ t z, GG μ d Cs (t, z) = 0 → z ∈ Metric.closedBall (0 : V m) R :=
    fun t z hz => mem_closedBall_zero_iff.mpr (hR t z hz)
  set B : Set I01 := {t | ∃ z, GG μ d Cs (t, z) = 0} with hB
  have Bclosed : IsClosed B := by
    set S : Set (I01 × V m) := (univ ×ˢ Metric.closedBall 0 R) ∩ {v | GG μ d Cs v = 0}
    have hS : IsCompact S := (isCompact_univ.prod ball).inter_right
      (isClosed_eq hcont continuous_const)
    have : B = Prod.fst '' S := by
      ext t
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨(t, z), ⟨⟨mem_univ _, inball _ _ hz⟩, hz⟩, rfl⟩
      · rintro ⟨v, ⟨-, hv⟩, rfl⟩
        exact ⟨v.2, hv⟩
    rw [this]
    exact (hS.image continuous_fst).isClosed
  have Bopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨z, hz⟩
    obtain ⟨r, -, -, h⟩ := local_structure hpd H t z hz univ univ_mem
    filter_upwards [h] with s hs
    obtain ⟨z', -, hz'⟩ := hs.2
    exact ⟨z', hz'⟩
  have zero0 : GG μ d Cs (t0, 0) = 0 := (zero_at_zero H 0).mpr rfl
  have Buniv : B = univ := IsClopen.eq_univ ⟨Bclosed, Bopen⟩ ⟨t0, 0, zero0⟩
  set A : Set I01 :=
    {t | ∃ z z', z ≠ z' ∧ GG μ d Cs (t, z) = 0 ∧ GG μ d Cs (t, z') = 0} with hA
  have Aopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨z, z', hne, hz, hz'⟩
    obtain ⟨U, U', hUo, hU'o, hzU, hz'U, hdisj⟩ := t2_separation hne
    obtain ⟨r, -, hr, h⟩ := local_structure hpd H t z hz U (hUo.mem_nhds hzU)
    obtain ⟨r', -, hr', h'⟩ := local_structure hpd H t z' hz' U' (hU'o.mem_nhds hz'U)
    filter_upwards [h, h'] with s hs hs'
    obtain ⟨u, hu, gu⟩ := hs.2
    obtain ⟨u', hu', gu'⟩ := hs'.2
    refine ⟨u, u', fun e => ?_, gu, gu'⟩
    exact Set.disjoint_left.mp hdisj (hr hu) (e ▸ hr' hu')
  have Aclosed : IsClosed A := by
    set S : Set (I01 × V m × V m) := {v | v.2.1 ≠ v.2.2 ∧ GG μ d Cs (v.1, v.2.1) = 0 ∧
      GG μ d Cs (v.1, v.2.2) = 0} with hS
    have c1 : Continuous fun v : I01 × V m × V m => (v.1, v.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have c2 : Continuous fun v : I01 × V m × V m => (v.1, v.2.2) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    set C : Set (I01 × V m × V m) := (univ ×ˢ (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R)) ∩
      ({v | GG μ d Cs (v.1, v.2.1) = 0} ∩ {v | GG μ d Cs (v.1, v.2.2) = 0}) with hC
    have Ccomp : IsCompact C := (isCompact_univ.prod (ball.prod ball)).inter_right
      ((isClosed_eq (hcont.comp c1) continuous_const).inter
        (isClosed_eq (hcont.comp c2) continuous_const))
    have SC : S ⊆ C := fun v h =>
      ⟨⟨mem_univ _, inball _ _ h.2.1, inball _ _ h.2.2⟩, h.2.1, h.2.2⟩
    have Sclosed : IsClosed S := by
      refine isClosed_of_closure_subset fun v hv => ?_
      have hvC : v ∈ C := closure_minimal SC Ccomp.isClosed hv
      refine ⟨fun e => ?_, hvC.2.1, hvC.2.2⟩
      obtain ⟨r, rpos, -, h⟩ := local_structure hpd H v.1 v.2.1 hvC.2.1 univ univ_mem
      have n1 : ∀ᶠ u in 𝓝 v, InjOn (fun z => GG μ d Cs (u.1, z)) (Metric.closedBall v.2.1 r) :=
        (continuous_fst.tendsto v).eventually (h.mono fun _ x => x.1)
      have n2 : ∀ᶠ u : I01 × V m × V m in 𝓝 v, u.2.1 ∈ Metric.closedBall v.2.1 r :=
        (continuous_fst.comp continuous_snd).tendsto v (Metric.closedBall_mem_nhds _ rpos)
      have n3 : ∀ᶠ u : I01 × V m × V m in 𝓝 v, u.2.2 ∈ Metric.closedBall v.2.1 r := by
        refine (continuous_snd.comp continuous_snd).tendsto v ?_
        show Metric.closedBall v.2.1 r ∈ 𝓝 v.2.2
        rw [← e]; exact Metric.closedBall_mem_nhds _ rpos
      obtain ⟨u, ⟨⟨u1, u2⟩, u3⟩, uS⟩ :=
        mem_closure_iff_nhds.mp hv _ (inter_mem (inter_mem n1 n2) n3)
      exact uS.1 (u1 u2 u3 (uS.2.1.trans uS.2.2.symm))
    have Scomp : IsCompact S := Ccomp.of_isClosed_subset Sclosed SC
    have : A = Prod.fst '' S := by
      ext t
      constructor
      · rintro ⟨z, z', h⟩
        exact ⟨(t, z, z'), h, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.2.1, v.2.2, hv⟩
    rw [this]
    exact (Scomp.image continuous_fst).isClosed
  have Aempty : A = ∅ := by
    rcases isClopen_iff.mp ⟨Aclosed, Aopen⟩ with h | h
    · exact h
    · exfalso
      have : t0 ∈ A := h ▸ mem_univ _
      obtain ⟨z, z', hne, hz, hz'⟩ := this
      exact hne (((zero_at_zero H z).mp hz).trans ((zero_at_zero H z').mp hz').symm)
  have one : t1 ∈ B := Buniv ▸ mem_univ _
  obtain ⟨z, hz⟩ := one
  refine ⟨z, hz, fun z' hz' => ?_⟩
  by_contra hne
  have : t1 ∈ A := ⟨z', z, hne, hz', hz⟩
  rw [Aempty] at this
  exact this

/-! ## The statement in the paper's variables -/

noncomputable def Lof (δ : Fin (m+1) → ℝ) (C : Fin (m+1) → α → ℝ) (x : α) : ℝ :=
  ∑ j, (δ j / ∑ i, δ i) * log (1 + C j x / ((∑ i, δ i) - δ j))

structure IsNash (δ : Fin (m+1) → ℝ) (μ : Measure α) (Cs : Fin (m+1) → α → ℝ)
    (z : Fin (m+1) → ℝ) (C : Fin (m+1) → α → ℝ) : Prop where
  zsum : ∑ i, z i = 0
  meas : ∀ i, AEMeasurable (C i) μ
  low : ∀ᵐ x ∂μ, ∀ i, -((∑ i, δ i) - δ i) < C i x
  eq : ∀ᵐ x ∂μ, ∀ i, C i x + δ i * log (1 + C i x / ((∑ i, δ i) - δ i))
    = z i + Cs i x + δ i * Lof δ C x
  mean : ∀ i, (∫ x, exp (-Lof δ C x) * C i x ∂μ) / (∫ x, exp (-Lof δ C x) ∂μ) = 0

theorem nash_existsUnique (hm2 : 1 ≤ m) (μ : Measure α) [IsProbabilityMeasure μ]
    (δ : Fin (m+1) → ℝ) (hpd : PD m (fun i => δ i / ∑ i, δ i))
    (Cs : Fin (m+1) → α → ℝ) (hδ : ∀ i, 0 < δ i) (hm : ∀ i, Measurable (Cs i))
    (hzero : ∀ x, ∑ i, Cs i x = 0)
    (hint : ∀ i, Integrable (fun x => exp (Cs i x / δ i)) μ) :
    ∃ z C, (∀ i, Measurable (C i)) ∧ IsNash δ μ Cs z C ∧
      ∀ z' C', IsNash δ μ Cs z' C' → z' = z ∧ ∀ᵐ x ∂μ, ∀ i, C' i x = C i x := by
  set Δ := ∑ i, δ i with hΔ
  have hΔ0 : 0 < Δ := Finset.sum_pos (fun i _ => hδ i) Finset.univ_nonempty
  set d : Full m := fun i => δ i / Δ with hdd
  have hd : ∀ i, 0 < d i := fun i => div_pos (hδ i) hΔ0
  have hsum : ∑ i, d i = 1 := by
    simp only [hdd, ← Finset.sum_div, ← hΔ]; exact div_self hΔ0.ne'
  set Cs' : Fin (m+1) → α → ℝ := fun i x => Cs i x / Δ with hCs'
  have H : Data μ d Cs' := by
    refine ⟨hm2, hd, hsum, fun i => (hm i).div_const _, fun x => ?_, fun i => ?_⟩
    · simp only [hCs', ← Finset.sum_div, hzero x, zero_div]
    · have e : (fun x => exp (Cs' i x / d i)) = fun x => exp (Cs i x / δ i) := by
        funext x
        simp only [hCs', hdd, div_div_div_cancel_right₀ hΔ0.ne']
      rw [e]; exact hint i
  have hd1p : ∀ i, 0 < 1 - d i := fun i => one_sub_pos H i
  have emin : ∀ i, Δ - δ i = Δ * (1 - d i) := fun i => by
    simp only [hdd]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hΔ0.ne']
  set t1 : I01 := ⟨1, right_mem_Icc.mpr zero_le_one⟩ with ht1
  have Csd : ∀ i x, Cs i x = Δ * Cs' i x := fun i x => (mul_div_cancel₀ _ hΔ0.ne').symm
  have dδ : ∀ i, δ i = Δ * d i := fun i => (mul_div_cancel₀ _ hΔ0.ne').symm
  have q : ∀ a : ℝ, Δ * (a / Δ) = a := fun a => mul_div_cancel₀ a hΔ0.ne'
  have harg : ∀ (c w : ℝ) (i : Fin (m+1)), c = Δ * (w - (1 - d i)) →
      1 + c / (Δ - δ i) = w / (1 - d i) := by
    intro c w i h
    have h2 := hΔ0.ne'
    have h3 := (hd1p i).ne'
    rw [h, emin i]; field_simp; ring
  have hL : ∀ (C : Fin (m+1) → α → ℝ) (w : Full m) (x : α),
      (∀ i, C i x = Δ * (w i - (1 - d i))) → (∀ i, 0 < w i) →
      Lof δ C x = (∑ i, d i * log (w i)) - kap d := by
    intro C w x h hw
    unfold Lof kap
    rw [← hΔ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [harg _ _ i (h i), log_div (hw i).ne' (hd1p i).ne']
    simp only [hdd]; ring
  set zOf : V m → Full m := fun y i => Δ * io m y i with hzOf
  set COf' : V m → Fin (m+1) → α → ℝ := fun y i x => Δ * cc d (st d Cs' 1 y x) i with hCOf
  have hT : ∀ y x, st d Cs' 1 y x ∈ T m := fun y x => st_mem H 1 y x
  have hLy : ∀ y x, Lof δ (COf' y) x = lam d (st d Cs' 1 y x) - kap d := fun y x =>
    hL (COf' y) (wv (st d Cs' 1 y x)) x (fun _ => rfl) (hT y x)
  have hE : ∀ y (C : Fin (m+1) → α → ℝ) (i : Fin (m+1)), (∀ᵐ x ∂μ, C i x = COf' y i x) →
      (∀ᵐ x ∂μ, Lof δ C x = lam d (st d Cs' 1 y x) - kap d) →
      ((∫ x, exp (-Lof δ C x) * C i x ∂μ) / (∫ x, exp (-Lof δ C x) ∂μ) = 0 ↔
        ∫ x, ee d Cs' 1 y x * cc d (st d Cs' 1 y x) i ∂μ = 0) := by
    intro y C i hC hLL
    have e : ∀ᵐ x ∂μ, exp (-Lof δ C x) = exp (kap d) * ee d Cs' 1 y x := by
      filter_upwards [hLL] with x hx
      rw [hx, neg_sub, sub_eq_add_neg, exp_add]; rfl
    have pos : 0 < ∫ x, exp (-Lof δ C x) ∂μ := by
      rw [integral_congr_ae e, integral_const_mul]
      exact mul_pos (exp_pos _) (integral_exp_pos (int_ee H t1.2 y))
    have num : ∫ x, exp (-Lof δ C x) * C i x ∂μ
        = (exp (kap d) * Δ) * ∫ x, ee d Cs' 1 y x * cc d (st d Cs' 1 y x) i ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [e, hC] with x h1 h2
      rw [h1, h2]; simp only [hCOf]; ring
    rw [div_eq_zero_iff, num]
    simp only [pos.ne', or_false, mul_eq_zero, (exp_pos (kap d)).ne', hΔ0.ne', false_or]
  have meas : ∀ y i, Measurable (COf' y i) := fun y i =>
    (((cont_wv i).measurable.comp (meas_st H 1 y)).sub_const _).const_mul Δ
  have mk : ∀ y, GG μ d Cs' (t1, y) = 0 → IsNash δ μ Cs (zOf y) (COf' y) := by
    intro y hy
    refine ⟨?_, fun i => (meas y i).aemeasurable, Eventually.of_forall fun x i => ?_,
      Eventually.of_forall fun x i => ?_, fun i => ?_⟩
    · simp only [hzOf, ← Finset.mul_sum, io_sum, mul_zero]
    · rw [← hΔ, emin i]
      have := mul_pos hΔ0 (hT y x i)
      simp only [hCOf, cc]; rw [mul_sub]; linarith
    · rw [← hΔ, harg (COf' y i x) _ i rfl, hLy y x,
        log_div (hT y x i).ne' (hd1p i).ne', Csd i x]
      have h := eqs H 1 y x i
      simp only [hCOf, hzOf, cc]
      rw [dδ i]
      simp only [cst] at h
      linear_combination Δ * h
    · exact (hE y (COf' y) i (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall (hLy y))).mpr (zero_comp H t1 y hy i)
  have back : ∀ z C, IsNash δ μ Cs z C →
      ∃ y, GG μ d Cs' (t1, y) = 0 ∧ z = zOf y ∧ ∀ᵐ x ∂μ, ∀ i, C i x = COf' y i x := by
    intro z C h
    set zs : Full m := fun i => z i / Δ with hzs
    set y : V m := pr m zs with hy
    have zs0 : ∑ i, zs i = 0 := by simp only [hzs, ← Finset.sum_div, h.zsum, zero_div]
    have ioy : io m y = zs := io_pr zs0
    have hzy : z = zOf y := by
      funext i
      simp only [hzOf, ioy, hzs, q]
    have pt : ∀ᵐ x ∂μ, (∀ i, C i x = COf' y i x) ∧
        Lof δ C x = lam d (st d Cs' 1 y x) - kap d := by
      filter_upwards [h.low, h.eq] with x hlow heq
      set w : Full m := fun i => C i x / Δ + (1 - d i) with hw
      have hCw : ∀ i, C i x = Δ * (w i - (1 - d i)) := fun i => by
        simp only [hw, add_sub_cancel_right]; exact (q _).symm
      have wp : ∀ i, 0 < w i := by
        intro i
        have h1 := hlow i
        rw [← hΔ, emin i, hCw i] at h1
        have : 0 < Δ * w i := by rw [mul_sub] at h1; linarith
        exact (mul_pos_iff_of_pos_left hΔ0).mp this
      have hLw := hL C w x hCw wp
      set Lam := ∑ i, d i * log (w i) with hLam
      have stq : ∀ i, w i + d i * log (w i) - d i * Lam = zs i + Cs' i x + cst d i := by
        intro i
        have h1 := heq i
        rw [← hΔ, harg _ _ i (hCw i), hLw, log_div (wp i).ne' (hd1p i).ne', hCw i, Csd i x,
          ← q (z i), dδ i] at h1
        apply mul_left_cancel₀ hΔ0.ne'
        simp only [cst, hzs]
        linear_combination h1
      have wsum : ∑ i, w i = m := by
        have s : ∑ i, (w i + d i * log (w i) - d i * Lam) = ∑ i, (zs i + Cs' i x + cst d i) :=
          Finset.sum_congr rfl fun i _ => stq i
        have cs : ∑ i, cst d i = m := by
          unfold cst
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum,
            ← Finset.sum_mul, hsum]
          unfold kap
          simp
        have r : ∑ i, (zs i + Cs' i x + cst d i) = m := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, zs0, H.zero, cs]; ring
        have l : ∑ i, (w i + d i * log (w i) - d i * Lam) = ∑ i, w i := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
            ← hLam]; ring
        exact l.symm.trans (s.trans r)
      have hwv : wv (pr m w) = w := wv_pr wsum
      have mem : pr m w ∈ T m := fun i => by rw [hwv]; exact wp i
      have hlam : lam d (pr m w) = Lam := by unfold lam; rw [hwv]
      have hal : st d Cs' 1 y x = pr m w := by
        have : Psi d (pr m w) = bm d Cs' 1 y x := by
          have e : hfull d (pr m w) = fun i => zs i + Cs' i x + cst d i := by
            funext i
            simp only [hfull, hwv, hlam]; exact stq i
          unfold Psi bm
          rw [e, one_smul]
          funext j
          simp [hy]
        unfold st
        rw [← this, W_Psi hd hsum mem]
      refine ⟨fun i => ?_, ?_⟩
      · simp only [hCOf, cc, hal, hwv]; exact hCw i
      · rw [hLw, hal, hlam]
    have G : ∀ i, ∫ x, ee d Cs' 1 y x * cc d (st d Cs' 1 y x) i ∂μ = 0 := fun i =>
      (hE y C i (pt.mono fun x hx => hx.1 i) (pt.mono fun x hx => hx.2)).mp (h.mean i)
    have g : GG μ d Cs' (t1, y) = 0 := by
      funext j
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).integral_comp_comm
        (int_Fn H t1.2 y)
      exact this.symm.trans (G j.castSucc)
    exact ⟨y, g, hzy, pt.mono fun x hx => hx.1⟩
  obtain ⟨y, hy, huniq⟩ := existsUnique_zero hpd H
  refine ⟨zOf y, COf' y, meas y, mk y hy, fun z' C' h => ?_⟩
  obtain ⟨y', hy', e1, e2⟩ := back z' C' h
  rw [huniq y' hy'] at e1 e2
  exact ⟨e1, e2⟩

end AKPD

/-! # Four agents with equal risk tolerances -/

namespace AKPD
open Real MeasureTheory ProbabilityTheory
namespace Cert
noncomputable section

set_option maxHeartbeats 4000000

def pos0 (a b c d : ℝ) : ℝ :=
  (4096/243)*d^10 +
  (10240/81)*c*d^9 +
  (33968/81)*c^2*d^8 +
  (196306/243)*c^3*d^7 +
  (323023/324)*c^4*d^6 +
  (177001/216)*c^5*d^5 +
  (64961/144)*c^6*d^4 +
  (31229/192)*c^7*d^3 +
  (37121/1024)*c^8*d^2 +
  (2265/512)*c^9*d +
  (225/1024)*c^10 +
  (20480/243)*b*d^9 +
  (135872/243)*b*c*d^8 +
  (392612/243)*b*c^2*d^7 +
  (646046/243)*b*c^3*d^6 +
  (885005/324)*b*c^4*d^5 +
  (64961/36)*b*c^5*d^4 +
  (218603/288)*b*c^6*d^3 +
  (37121/192)*b*c^7*d^2 +
  (6795/256)*b*c^8*d +
  (375/256)*b*c^9 +
  (43712/243)*b^2*d^8 +
  (252800/243)*b^2*c*d^7 +
  (624412/243)*b^2*c^2*d^6 +
  (285313/81)*b^2*c^3*d^5

lemma pos0_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos0 a b c d := by
  unfold pos0; positivity

def pos1 (a b c d : ℝ) : ℝ :=
  (1885957/648)*b^2*c^4*d^4 +
  (39683/27)*b^2*c^5*d^3 +
  (62893/144)*b^2*c^6*d^2 +
  (105125/1536)*b^2*c^7*d +
  (4329/1024)*b^2*c^8 +
  (51968/243)*b^3*d^7 +
  (257144/243)*b^3*c*d^6 +
  (176522/81)*b^3*c^2*d^5 +
  (584251/243)*b^3*c^3*d^4 +
  (54697/36)*b^3*c^4*d^3 +
  (234097/432)*b^3*c^5*d^2 +
  (227669/2304)*b^3*c^6*d +
  (10595/1536)*b^3*c^7 +
  (37628/243)*b^4*d^6 +
  (155414/243)*b^4*c*d^5 +
  (257858/243)*b^4*c^2*d^4 +
  (1741783/1944)*b^4*c^3*d^3 +
  (1036115/2592)*b^4*c^4*d^2 +
  (6275/72)*b^4*c^5*d +
  (5351/768)*b^4*c^6 +
  (17012/243)*b^5*d^5 +
  (56684/243)*b^5*c*d^4 +
  (288235/972)*b^5*c^2*d^3 +
  (114547/648)*b^5*c^3*d^2 +
  (31097/648)*b^5*c^4*d

lemma pos1_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos1 a b c d := by
  unfold pos1; positivity

def pos2 (a b c d : ℝ) : ℝ :=
  (121/27)*b^5*c^5 +
  (4718/243)*b^6*d^4 +
  (12068/243)*b^6*c*d^3 +
  (7231/162)*b^6*c^2*d^2 +
  (62713/3888)*b^6*c^3*d +
  (4711/2592)*b^6*c^4 +
  (752/243)*b^7*d^3 +
  (1367/243)*b^7*c*d^2 +
  (5971/1944)*b^7*c^2*d +
  (1727/3888)*b^7*c^3 +
  (239/972)*b^8*d^2 +
  (541/1944)*b^8*c*d +
  (29/486)*b^8*c^2 +
  (7/972)*b^9*d +
  (7/1944)*b^9*c +
  (10240/243)*a*d^9 +
  (67936/243)*a*c*d^8 +
  (196306/243)*a*c^2*d^7 +
  (323023/243)*a*c^3*d^6 +
  (885005/648)*a*c^4*d^5 +
  (64961/72)*a*c^5*d^4 +
  (218603/576)*a*c^6*d^3 +
  (37121/384)*a*c^7*d^2 +
  (6795/512)*a*c^8*d +
  (375/512)*a*c^9

lemma pos2_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos2 a b c d := by
  unfold pos2; positivity

def pos3 (a b c d : ℝ) : ℝ :=
  (43712/243)*a*b*d^8 +
  (252800/243)*a*b*c*d^7 +
  (624412/243)*a*b*c^2*d^6 +
  (285313/81)*a*b*c^3*d^5 +
  (1885957/648)*a*b*c^4*d^4 +
  (39683/27)*a*b*c^5*d^3 +
  (62893/144)*a*b*c^6*d^2 +
  (105125/1536)*a*b*c^7*d +
  (4329/1024)*a*b*c^8 +
  (25984/81)*a*b^2*d^7 +
  (128572/81)*a*b^2*c*d^6 +
  (88261/27)*a*b^2*c^2*d^5 +
  (584251/162)*a*b^2*c^3*d^4 +
  (54697/24)*a*b^2*c^4*d^3 +
  (234097/288)*a*b^2*c^5*d^2 +
  (227669/1536)*a*b^2*c^6*d +
  (10595/1024)*a*b^2*c^7 +
  (75256/243)*a*b^3*d^6 +
  (310828/243)*a*b^3*c*d^5 +
  (515716/243)*a*b^3*c^2*d^4 +
  (1741783/972)*a*b^3*c^3*d^3 +
  (1036115/1296)*a*b^3*c^4*d^2 +
  (6275/36)*a*b^3*c^5*d +
  (5351/384)*a*b^3*c^6 +
  (42530/243)*a*b^4*d^5

lemma pos3_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos3 a b c d := by
  unfold pos3; positivity

def pos4 (a b c d : ℝ) : ℝ :=
  (141710/243)*a*b^4*c*d^4 +
  (1441175/1944)*a*b^4*c^2*d^3 +
  (572735/1296)*a*b^4*c^3*d^2 +
  (155485/1296)*a*b^4*c^4*d +
  (605/54)*a*b^4*c^5 +
  (4718/81)*a*b^5*d^4 +
  (12068/81)*a*b^5*c*d^3 +
  (7231/54)*a*b^5*c^2*d^2 +
  (62713/1296)*a*b^5*c^3*d +
  (4711/864)*a*b^5*c^4 +
  (2632/243)*a*b^6*d^3 +
  (9569/486)*a*b^6*c*d^2 +
  (41797/3888)*a*b^6*c^2*d +
  (12089/7776)*a*b^6*c^3 +
  (239/243)*a*b^7*d^2 +
  (541/486)*a*b^7*c*d +
  (58/243)*a*b^7*c^2 +
  (7/216)*a*b^8*d +
  (7/432)*a*b^8*c +
  (3248/81)*a^2*d^8 +
  (56494/243)*a^2*c*d^7 +
  (279755/486)*a^2*c^2*d^6 +
  (256247/324)*a^2*c^3*d^5 +
  (848669/1296)*a^2*c^4*d^4 +
  (572285/1728)*a^2*c^5*d^3

lemma pos4_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos4 a b c d := by
  unfold pos4; positivity

def pos5 (a b c d : ℝ) : ℝ :=
  (226747/2304)*a^2*c^6*d^2 +
  (23585/1536)*a^2*c^7*d +
  (477/512)*a^2*c^8 +
  (35036/243)*a^2*b*d^7 +
  (173794/243)*a^2*b*c*d^6 +
  (26575/18)*a^2*b*c^2*d^5 +
  (132209/81)*a^2*b*c^3*d^4 +
  (892333/864)*a^2*b*c^4*d^3 +
  (212047/576)*a^2*b*c^5*d^2 +
  (102521/1536)*a^2*b*c^6*d +
  (4669/1024)*a^2*b*c^7 +
  (17056/81)*a^2*b^2*d^6 +
  (23537/27)*a^2*b^2*c*d^5 +
  (469555/324)*a^2*b^2*c^2*d^4 +
  (793813/648)*a^2*b^2*c^3*d^3 +
  (471685/864)*a^2*b^2*c^4*d^2 +
  (60515/512)*a^2*b^2*c^5*d +
  (28295/3072)*a^2*b^2*c^6 +
  (12962/81)*a^2*b^3*d^5 +
  (129811/243)*a^2*b^3*c*d^4 +
  (165169/243)*a^2*b^3*c^2*d^3 +
  (131077/324)*a^2*b^3*c^3*d^2 +
  (2258929/20736)*a^2*b^3*c^4*d +
  (136499/13824)*a^2*b^3*c^5 +
  (16298/243)*a^2*b^4*d^4

lemma pos5_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos5 a b c d := by
  unfold pos5; positivity

def pos6 (a b c d : ℝ) : ℝ :=
  (333833/1944)*a^2*b^4*c*d^3 +
  (22189/144)*a^2*b^4*c^2*d^2 +
  (35765/648)*a^2*b^4*c^3*d +
  (20767/3456)*a^2*b^4*c^4 +
  (4871/324)*a^2*b^5*d^3 +
  (1967/72)*a^2*b^5*c*d^2 +
  (19175/1296)*a^2*b^5*c^2*d +
  (5339/2592)*a^2*b^5*c^3 +
  (515/324)*a^2*b^6*d^2 +
  (6985/3888)*a^2*b^6*c*d +
  (2891/7776)*a^2*b^6*c^2 +
  (115/1944)*a^2*b^7*d +
  (115/3888)*a^2*b^7*c +
  (4526/243)*a^3*d^7 +
  (7537/81)*a^3*c*d^6 +
  (62653/324)*a^3*c^2*d^5 +
  (209003/972)*a^3*c^3*d^4 +
  (235969/1728)*a^3*c^4*d^3 +
  (167947/3456)*a^3*c^5*d^2 +
  (39947/4608)*a^3*c^6*d +
  (853/1536)*a^3*c^7 +
  (13540/243)*a^3*b*d^6 +
  (56419/243)*a^3*b*c*d^5 +
  (377233/972)*a^3*b*c^2*d^4 +
  (79957/243)*a^3*b*c^3*d^3

lemma pos6_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos6 a b c d := by
  unfold pos6; positivity

def pos7 (a b c d : ℝ) : ℝ :=
  (94735/648)*a^3*b*c^4*d^2 +
  (143035/4608)*a^3*b*c^5*d +
  (2297/1024)*a^3*b*c^6 +
  (15799/243)*a^3*b^2*d^5 +
  (106013/486)*a^3*b^2*c*d^4 +
  (540853/1944)*a^3*b^2*c^2*d^3 +
  (213727/1296)*a^3*b^2*c^3*d^2 +
  (1801267/41472)*a^3*b^2*c^4*d +
  (99737/27648)*a^3*b^2*c^5 +
  (3002/81)*a^3*b^3*d^4 +
  (92473/972)*a^3*b^3*c*d^3 +
  (55081/648)*a^3*b^3*c^2*d^2 +
  (115615/3888)*a^3*b^3*c^3*d +
  (15191/5184)*a^3*b^3*c^4 +
  (20425/1944)*a^3*b^4*d^3 +
  (74165/3888)*a^3*b^4*c*d^2 +
  (4915/486)*a^3*b^4*c^2*d +
  (2455/1944)*a^3*b^4*c^3 +
  (1289/972)*a^3*b^5*d^2 +
  (5807/3888)*a^3*b^5*c*d +
  (2177/7776)*a^3*b^5*c^2 +
  (217/3888)*a^3*b^6*d +
  (217/7776)*a^3*b^6*c +
  (4469/972)*a^4*d^6 +
  (37717/1944)*a^4*c*d^5

lemma pos7_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos7 a b c d := by
  unfold pos7; positivity

def pos8 (a b c d : ℝ) : ℝ :=
  (127457/3888)*a^4*c^2*d^4 +
  (434903/15552)*a^4*c^3*d^3 +
  (512315/41472)*a^4*c^4*d^2 +
  (11597/4608)*a^4*c^5*d +
  (7379/62208)*a^4*c^6 +
  (10903/972)*a^4*b*d^5 +
  (36973/972)*a^4*b*c*d^4 +
  (379411/7776)*a^4*b*c^2*d^3 +
  (148885/5184)*a^4*b*c^3*d^2 +
  (299875/41472)*a^4*b*c^4*d +
  (9695/27648)*a^4*b*c^5 +
  (2159/216)*a^4*b^2*d^4 +
  (16723/648)*a^4*b^2*c*d^3 +
  (9889/432)*a^4*b^2*c^2*d^2 +
  (316933/41472)*a^4*b^2*c^3*d +
  (16201/27648)*a^4*b^2*c^4 +
  (3769/972)*a^4*b^3*d^3 +
  (27331/3888)*a^4*b^3*c*d^2 +
  (222373/62208)*a^4*b^3*c^2*d +
  (42449/124416)*a^4*b^3*c^3 +
  (4717/7776)*a^4*b^4*d^2 +
  (659/972)*a^4*b^4*c*d +
  (6259/62208)*a^4*b^4*c^2 +
  (37/1296)*a^4*b^5*d +
  (37/2592)*a^4*b^5*c

lemma pos8_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos8 a b c d := by
  unfold pos8; positivity

def pos9 (a b c d : ℝ) : ℝ :=
  (131/216)*a^5*d^5 +
  (4087/1944)*a^5*c*d^4 +
  (42587/15552)*a^5*c^2*d^3 +
  (16645/10368)*a^5*c^3*d^2 +
  (15577/41472)*a^5*c^4*d +
  (1487/124416)*a^5*c^5 +
  (2279/1944)*a^5*b*d^4 +
  (746/243)*a^5*b*c*d^3 +
  (65/24)*a^5*b*c^2*d^2 +
  (34789/41472)*a^5*b*c^3*d +
  (817/27648)*a^5*b*c^4 +
  (235/324)*a^5*b^2*d^3 +
  (1135/864)*a^5*b^2*c*d^2 +
  (25877/41472)*a^5*b^2*c^2*d +
  (1981/82944)*a^5*b^2*c^3 +
  (65/432)*a^5*b^3*d^2 +
  (643/3888)*a^5*b^3*c*d +
  (407/31104)*a^5*b^3*c^2 +
  (29/3888)*a^5*b^4*d +
  (29/7776)*a^5*b^4*c +
  (157/3888)*a^6*d^4 +
  (191/1728)*a^6*c*d^3 +
  (2075/20736)*a^6*c^2*d^2 +
  (3635/124416)*a^6*c^3*d +
  (1/248832)*a^6*c^4

lemma pos9_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos9 a b c d := by
  unfold pos9; positivity

def pos10 (a b c d : ℝ) : ℝ :=
  (463/7776)*a^6*b*d^3 +
  (1691/15552)*a^6*b*c*d^2 +
  (5995/124416)*a^6*b*c^2*d +
  (5/248832)*a^6*b*c^3 +
  (151/7776)*a^6*b^2*d^2 +
  (2563/124416)*a^6*b^2*c*d +
  (1/248832)*a^6*b^2*c^2 +
  (49/62208)*a^6*b^3*d +
  (49/124416)*a^6*b^3*c +
  (19/15552)*a^7*d^3 +
  (77/31104)*a^7*c*d^2 +
  (155/124416)*a^7*c^2*d +
  (5/3888)*a^7*b*d^2 +
  (163/124416)*a^7*b*c*d +
  (1/248832)*a^7*b*c^2 +
  (1/41472)*a^7*b^2*d +
  (1/82944)*a^8*d^2 +
  (1/62208)*a^8*c*d +
  (1/124416)*a^8*b*d

lemma pos10_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pos10 a b c d := by
  unfold pos10; positivity

def squares (a b c : ℝ) : ℝ :=
  (1/248832)*(a^4*c^2*(a^2 - a*c - 88*c^2)^2) +
  (1/248832)*(a^4*b*c*(a^2 - 180*c^2)^2) +
  (1/82944)*(a^5*b^2*c*(a - 14*c)^2)

lemma squares_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ squares a b c := by
  unfold squares; positivity

def total (a b c d : ℝ) : ℝ := pos0 a b c d + pos1 a b c d + pos2 a b c d + pos3 a b c d + pos4 a b c d + pos5 a b c d + pos6 a b c d + pos7 a b c d + pos8 a b c d + pos9 a b c d + pos10 a b c d + squares a b c

lemma total_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) :
    0 < total a b c d := by

  have h0 := pos0_nonneg ha hb hc hd.le
  have h1 := pos1_nonneg ha hb hc hd.le
  have h2 := pos2_nonneg ha hb hc hd.le
  have h3 := pos3_nonneg ha hb hc hd.le
  have h4 := pos4_nonneg ha hb hc hd.le
  have h5 := pos5_nonneg ha hb hc hd.le
  have h6 := pos6_nonneg ha hb hc hd.le
  have h7 := pos7_nonneg ha hb hc hd.le
  have h8 := pos8_nonneg ha hb hc hd.le
  have h9 := pos9_nonneg ha hb hc hd.le
  have h10 := pos10_nonneg ha hb hc hd.le
  have hs := squares_nonneg ha hb hc
  have key : 0 < pos0 a b c d := by
    have : 0 < (4096/243)*d^10 := by positivity
    refine lt_of_lt_of_le this ?_
    unfold pos0

    have e : ∀ x y : ℝ, 0 ≤ x → y ≤ x + y := fun x y h => le_add_of_nonneg_left h

    have o : 0 ≤ (10240/81)*c*d^9 +
      (33968/81)*c^2*d^8 +
      (196306/243)*c^3*d^7 +
      (323023/324)*c^4*d^6 +
      (177001/216)*c^5*d^5 +
      (64961/144)*c^6*d^4 +
      (31229/192)*c^7*d^3 +
      (37121/1024)*c^8*d^2 +
      (2265/512)*c^9*d +
      (225/1024)*c^10 +
      (20480/243)*b*d^9 +
      (135872/243)*b*c*d^8 +
      (392612/243)*b*c^2*d^7 +
      (646046/243)*b*c^3*d^6 +
      (885005/324)*b*c^4*d^5 +
      (64961/36)*b*c^5*d^4 +
      (218603/288)*b*c^6*d^3 +
      (37121/192)*b*c^7*d^2 +
      (6795/256)*b*c^8*d +
      (375/256)*b*c^9 +
      (43712/243)*b^2*d^8 +
      (252800/243)*b^2*c*d^7 +
      (624412/243)*b^2*c^2*d^6 +
      (285313/81)*b^2*c^3*d^5 := by positivity
    linarith
  unfold total
  linarith

noncomputable def Nh (t1 t2 t3 t4 s : ℝ) : ℝ :=
  let A := t1*((t2+s)*(t3+s)*(t4+s)) + t2*((t1+s)*(t3+s)*(t4+s))
    + t3*((t1+s)*(t2+s)*(t4+s)) + t4*((t1+s)*(t2+s)*(t3+s))
  let e3 := t2*t3*t4 + t1*t3*t4 + t1*t2*t4 + t1*t2*t3
  let Pt := t1*t2*t3*t4
  let Pu := (t1+s)*(t2+s)*(t3+s)*(t4+s)
  let Hn := s*e3
  let Pn := t1^2+t2^2+t3^2+t4^2 - 36*s^2
  (16*s^2*A*Pt + 36*s^2*Hn*Pu - 48*s^2*Pt*Pu) - Pn*(4*A*Pt + A*Hn - 16*Pt*Pu)/4

lemma Nh_eq (a b c d : ℝ) :
    Nh (d+c+b+a) (d+c+b) (d+c) d ((a+2*b+3*c+4*d)/12) = total a b c d := by
  unfold Nh total squares pos0 pos1 pos2 pos3 pos4 pos5 pos6 pos7 pos8 pos9 pos10
  ring

end
end Cert

noncomputable def S4 (t : Fin 4 → ℝ) : ℝ := (∑ i, t i / (t i + 1)) / 4
noncomputable def H4 (t : Fin 4 → ℝ) : ℝ := (∑ i, (t i)⁻¹) / 4
noncomputable def Q4 (t : Fin 4 → ℝ) : ℝ := (∑ i, (t i)^2) / 4
noncomputable def F4 (t : Fin 4 → ℝ) : ℝ :=
  S4 t * (3 * H4 t + 1)^2 - (Q4 t - 9 + 9 * H4 t - 3) * (S4 t * (1 + H4 t) - 1)

lemma F4_perm (t : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) : F4 (t ∘ σ) = F4 t := by
  have a : S4 (t ∘ σ) = S4 t := by
    unfold S4; congr 1; exact Equiv.sum_comp σ (fun i => t i / (t i + 1))
  have b : H4 (t ∘ σ) = H4 t := by
    unfold H4; congr 1; exact Equiv.sum_comp σ (fun i => (t i)⁻¹)
  have c : Q4 (t ∘ σ) = Q4 t := by
    unfold Q4; congr 1; exact Equiv.sum_comp σ (fun i => (t i)^2)
  unfold F4; rw [a, b, c]

set_option maxHeartbeats 1000000 in
lemma F4_pos_sorted (u : Fin 4 → ℝ) (mono : Monotone u) (pos : ∀ i, 0 < u i)
    (sum : ∑ i, u i = 12) : 0 < F4 u := by
  have h01 : u 0 ≤ u 1 := mono (by decide)
  have h12 : u 1 ≤ u 2 := mono (by decide)
  have h23 : u 2 ≤ u 3 := mono (by decide)
  have tp := Cert.total_pos (a := u 3 - u 2) (b := u 2 - u 1) (c := u 1 - u 0) (d := u 0)
    (sub_nonneg.mpr h23) (sub_nonneg.mpr h12) (sub_nonneg.mpr h01) (pos 0)
  rw [Fin.sum_univ_four] at sum
  have e := Cert.Nh_eq (u 3 - u 2) (u 2 - u 1) (u 1 - u 0) (u 0)
  have s1 : (u 3 - u 2 + 2 * (u 2 - u 1) + 3 * (u 1 - u 0) + 4 * u 0) / 12 = 1 := by
    linarith
  have r1 : u 0 + (u 1 - u 0) + (u 2 - u 1) + (u 3 - u 2) = u 3 := by ring
  have r2 : u 0 + (u 1 - u 0) + (u 2 - u 1) = u 2 := by ring
  have r3 : u 0 + (u 1 - u 0) = u 1 := by ring
  rw [s1, r1, r2, r3] at e
  rw [← e] at tp
  have p0 := pos 0
  have p1 := pos 1
  have p2 := pos 2
  have p3 := pos 3
  have key : Cert.Nh (u 3) (u 2) (u 1) (u 0) 1
      = 16 * (u 0 * u 1 * u 2 * u 3) * ((u 0 + 1) * (u 1 + 1) * (u 2 + 1) * (u 3 + 1)) * F4 u := by
    unfold Cert.Nh F4 S4 H4 Q4
    simp only [Fin.sum_univ_four]
    have q0 : u 0 + 1 ≠ 0 := by positivity
    have q1 : u 1 + 1 ≠ 0 := by positivity
    have q2 : u 2 + 1 ≠ 0 := by positivity
    have q3 : u 3 + 1 ≠ 0 := by positivity
    have n0 := p0.ne'
    have n1 := p1.ne'
    have n2 := p2.ne'
    have n3 := p3.ne'
    field_simp
    ring
  rw [key] at tp
  exact (mul_pos_iff_of_pos_left (by positivity)).mp tp

lemma F4_pos (t : Fin 4 → ℝ) (pos : ∀ i, 0 < t i) (sum : ∑ i, t i = 12) : 0 < F4 t := by
  have h := F4_pos_sorted (t ∘ Tuple.sort t) (Tuple.monotone_sort t) (fun _ => pos _)
    ((Equiv.sum_comp (Tuple.sort t) t).trans sum)
  rwa [F4_perm] at h

/-- Positive definiteness in the variables `t = 4w`. -/
lemma quad_pos (t g : Fin 4 → ℝ) (pos : ∀ i, 0 < t i) (sum : ∑ i, t i = 12)
    (gs : ∑ i, g i = 0) (g0 : g ≠ 0) :
    0 < ∑ i, t i / (t i + 1) * (g i)^2
      - (∑ i, t i / (t i + 1) * g i)^2 / (∑ i, t i / (t i + 1))
      + (∑ i, g i * (t i - 3)) * (∑ i, t i / (t i + 1) * g i) / (∑ i, t i / (t i + 1)) := by
  set b : Fin 4 → ℝ := fun i => t i / (t i + 1) with hb
  have bp : ∀ i, 0 < b i := fun i => div_pos (pos i) (by linarith [pos i])
  set B := ∑ i, b i with hB
  have Bp : 0 < B := Finset.sum_pos (fun i _ => bp i) Finset.univ_nonempty
  set P1 := ∑ i, b i * g i with hP1
  set X := ∑ i, g i * (t i - 3) with hX
  set mb := P1 / B with hmb
  set h : Fin 4 → ℝ := fun i => g i - mb with hh
  set S := S4 t with hS
  have BS : B = 4 * S := by
    have e : S = B / 4 := rfl
    rw [e]; ring
  have Sp : 0 < S := by linarith
  set T := ∑ i, b i * (h i)^2 with hT
  have mbB : mb * B = P1 := div_mul_cancel₀ _ Bp.ne'
  have bh : ∑ i, b i * h i = 0 := by
    have : ∑ i, b i * h i = P1 - B * mb := by
      rw [hP1, hB, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hh]; ring
    rw [this, mul_comm, mbB, sub_self]
  have TE : T = ∑ i, b i * (g i)^2 - P1^2 / B := by
    have : T = ∑ i, b i * (g i)^2 - 2 * mb * P1 + mb^2 * B := by
      rw [hP1, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hh]; ring
    rw [this, hmb]; field_simp; ring
  have Tp : 0 < T := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_nonneg (bp i).le (sq_nonneg _))
      fun e => g0 ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (bp i).le (sq_nonneg (h i)))).mp e.symm
    have gm : ∀ i, g i = mb := fun i => by
      have := z i (Finset.mem_univ i)
      rw [mul_eq_zero, or_iff_right (bp i).ne', sq_eq_zero_iff] at this
      simp only [hh] at this; linarith
    simp only [gm, Fin.sum_univ_four] at gs
    funext i; rw [gm i, Pi.zero_apply]; linarith
  set f : Fin 4 → ℝ := fun i => t i - 3 with hf
  set g' : Fin 4 → ℝ := fun i => b i - S with hg'
  have fs : ∑ i, f i = 0 := by
    simp only [hf, Finset.sum_sub_distrib, sum]; norm_num
  have XE : X = ∑ i, f i * h i := by
    have : ∑ i, f i * h i = X - mb * ∑ i, f i := by
      rw [hX, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hh, hf]; ring
    rw [this, fs, mul_zero, sub_zero]
  have YE : P1 = ∑ i, g' i * h i := by
    have : ∑ i, g' i * h i = ∑ i, b i * h i - S * (∑ i, g i - 4 * mb) := by
      have c : ∑ i, g i - 4 * mb = ∑ i, h i := by
        simp only [hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [c, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hg']; ring
    rw [this, bh, gs, zero_sub, zero_sub, mul_neg, neg_neg, hmb, BS]
    have := Sp.ne'
    field_simp
  have goal : 0 < B * T + X * P1 := by
    set Ff := ∑ i, (f i)^2 / b i with hFf
    set Gg := ∑ i, (g' i)^2 / b i with hGg
    set Fg := ∑ i, f i * g' i / b i with hFg
    have Ff0 : 0 ≤ Ff := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (bp i).le
    rcases eq_or_lt_of_le Ff0 with F0 | Fp
    · have z := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => div_nonneg (sq_nonneg (f i)) (bp i).le)).mp F0.symm
      have fz : ∀ i, f i = 0 := fun i => by
        have := z i (Finset.mem_univ i)
        rwa [div_eq_zero_iff, or_iff_left (bp i).ne', sq_eq_zero_iff] at this
      have : X = 0 := by rw [XE]; simp [fz]
      rw [this, zero_mul, add_zero]; exact mul_pos Bp Tp
    have inv : ∀ i, (b i)⁻¹ = 1 + (t i)⁻¹ := fun i => by
      have := (pos i).ne'
      have : t i + 1 ≠ 0 := by linarith [pos i]
      simp only [hb]; field_simp
    set H := H4 t with hH
    set Q := Q4 t with hQ
    have Hs : ∑ i, (t i)⁻¹ = 4 * H := by
      have e : H = (∑ i, (t i)⁻¹) / 4 := rfl
      rw [e]; ring
    have Qs : ∑ i, (t i)^2 = 4 * Q := by
      have e : Q = (∑ i, (t i)^2) / 4 := rfl
      rw [e]; ring
    have Hp : 0 < H := div_pos (Finset.sum_pos (fun i _ => inv_pos.mpr (pos i))
      Finset.univ_nonempty) (by norm_num)
    have eF : Ff = 4 * (Q - 9 + 9 * H - 3) := by
      have : ∀ i, (f i)^2 / b i = (t i)^2 - 5 * t i + 3 + 9 * (t i)⁻¹ := fun i => by
        have := (pos i).ne'
        rw [div_eq_mul_inv, inv]; simp only [hf]; field_simp; ring
      rw [hFf]
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Qs, Hs, sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have eG : Gg = 4 * (S * (S * (1 + H) - 1)) := by
      have : ∀ i, (g' i)^2 / b i = b i - 2 * S + S^2 * (1 + (t i)⁻¹) := fun i => by
        rw [← inv]
        have := (bp i).ne'
        simp only [hg']; field_simp; ring
      rw [hGg]
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Hs, ← hB,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, BS]
      push_cast; ring
    have eC : Fg = 4 * S * (3 * H - 1) := by
      have : ∀ i, f i * g' i / b i = t i - 3 - S * f i - S * (f i * (t i)⁻¹) := fun i => by
        have e : f i * g' i / b i = f i - S * (f i * (b i)⁻¹) := by
          have := (bp i).ne'
          simp only [hg']; field_simp
        rw [e, inv]; simp only [hf]; ring
      have fi : ∀ i, f i * (t i)⁻¹ = 1 - 3 * (t i)⁻¹ := fun i => by
        have := (pos i).ne'
        simp only [hf]; field_simp
      rw [hFg]
      simp only [this, fi, Finset.sum_sub_distrib, ← Finset.mul_sum, fs, Hs, sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have F := F4_pos t pos sum
    unfold F4 at F
    rw [← hS, ← hH, ← hQ] at F
    set M := 4 * S * (3 * H + 1) with hM
    have Mp : 0 < M := by positivity
    have FG : Ff * Gg < M^2 := by
      have := mul_pos Sp F
      rw [eF, eG, hM]
      nlinarith [this]
    set r := M / Ff with hr
    have rp : 0 < r := div_pos Mp Fp
    have small : r^2 * Ff - 2 * r * Fg + Gg < 4 * B * r := by
      have e1 : r * Ff = M := div_mul_cancel₀ _ Fp.ne'
      have e2 : Gg < r * M := by
        rw [hr, div_mul_eq_mul_div, lt_div_iff₀ Fp]; linarith [FG]
      have e3 : M = 2 * B + Fg := by rw [hM, BS, eC]; ring
      have e4 : r^2 * Ff = r * M := by rw [← e1]; ring
      have e5 : 4 * B * r = 2 * (r * M) - 2 * r * Fg := by rw [e3]; ring
      linarith
    have cs : (r * X - P1)^2 ≤ (r^2 * Ff - 2 * r * Fg + Gg) * T := by
      have l : r * X - P1 = ∑ i, (r * f i - g' i) * h i := by
        rw [XE, YE, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have q : ∑ i, (r * f i - g' i)^2 / b i = r^2 * Ff - 2 * r * Fg + Gg := by
        rw [hFf, hFg, hGg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          have := (bp i).ne'
          field_simp; ring
      rw [l, ← q]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => div_nonneg (sq_nonneg _) (bp i).le)
        (fun i _ => mul_nonneg (bp i).le (sq_nonneg _)) (fun i _ => le_of_eq ?_)
      have := (bp i).ne'
      field_simp
    have s2 : (r^2 * Ff - 2 * r * Fg + Gg) * T < 4 * B * r * T :=
      mul_lt_mul_of_pos_right small Tp
    have am : -(4 * r * (X * P1)) ≤ (r * X - P1)^2 := by
      have e : (r * X - P1)^2 + 4 * r * (X * P1) = (r * X + P1)^2 := by ring
      linarith only [e, sq_nonneg (r * X + P1)]
    have : 0 < 4 * r * (B * T + X * P1) := by
      have e : 4 * r * (B * T + X * P1) = 4 * B * r * T + 4 * r * (X * P1) := by ring
      linarith only [e, am, cs, s2]
    exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  have e : T + X * P1 / B = (B * T + X * P1) / B := by field_simp
  rw [← TE, e]
  exact div_pos goal Bp

lemma pd_four : PD 3 (fun _ => 1/4) := by
  intro w g wp ws gs g0
  have s : ∑ i, w i = 3 := by rw [ws]; norm_num
  set t : Fin 4 → ℝ := fun i => 4 * w i with ht
  have tp : ∀ i, 0 < t i := fun i => mul_pos (by norm_num) (wp i)
  have ts : ∑ i, t i = 12 := by simp only [ht, ← Finset.mul_sum, s]; norm_num
  have h := quad_pos t g tp ts gs g0
  have beq : ∀ i, w i / (w i + 1/4) = t i / (t i + 1) := fun i => by
    have := wp i
    have : w i + 1/4 ≠ 0 := by positivity
    have : 4 * w i + 1 ≠ 0 := by positivity
    simp only [ht]; field_simp
  have we : ∀ i, w i = t i / 4 := fun i => by simp only [ht]; ring
  simp only [beq]
  set b : Fin 4 → ℝ := fun i => t i / (t i + 1) with hb
  have bt : ∀ i, t i / (t i + 1) = b i := fun _ => rfl
  simp only [bt] at h ⊢
  have Bp : 0 < ∑ i, b i :=
    Finset.sum_pos (fun i _ => div_pos (tp i) (by linarith [tp i])) Finset.univ_nonempty
  have S : ∑ j, (1/4 : ℝ) * b j = (∑ i, b i) / 4 := by rw [← Finset.mul_sum]; ring
  rw [S]
  set L := -(∑ j, b j * g j) / ((∑ i, b i) / 4) with hL
  have e : ∑ i, g i * (b i * (g i + 1/4 * L) - (w i - (1 - 1/4)) * L)
      = ∑ i, b i * (g i)^2 + L/4 * (∑ i, b i * g i - ∑ i, g i * (t i - 3)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [we i]; ring
  rw [e]
  refine lt_of_lt_of_eq h ?_
  rw [hL]
  have := Bp.ne'
  field_simp
  ring

variable {α : Type*} [MeasurableSpace α]

/-- **Four agents with equal risk tolerances: the Nash equilibrium exists and is unique**, on an
arbitrary probability space. -/
theorem akn4_equal_existsUnique (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) (hc : 0 < c)
    (Cs : Fin 4 → α → ℝ) (hm : ∀ i, Measurable (Cs i)) (hzero : ∀ x, ∑ i, Cs i x = 0)
    (hint : ∀ i, Integrable (fun x => exp (Cs i x / c)) μ) :
    ∃ z C, (∀ i, Measurable (C i)) ∧ IsNash (fun _ : Fin 4 => c) μ Cs z C ∧
      ∀ z' C', IsNash (fun _ : Fin 4 => c) μ Cs z' C' → z' = z ∧ ∀ᵐ x ∂μ, ∀ i, C' i x = C i x := by
  refine nash_existsUnique (m := 3) (by norm_num) μ (fun _ => c) ?_ Cs (fun _ => hc) hm hzero hint
  have e : (fun _ : Fin 4 => c / ∑ _i : Fin 4, c) = fun _ => (1/4 : ℝ) := by
    funext _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := hc.ne'
    push_cast; field_simp
  show PD 3 (fun _ : Fin 4 => c / ∑ _i : Fin 4, c)
  rw [e]; exact pd_four

/-! ## Nonvacuity: a standard Gaussian state, unbounded endowments; the equilibrium has trade -/

noncomputable def gCs : Fin 4 → ℝ → ℝ := ![fun x => x, fun x => -x, fun _ => 0, fun _ => 0]

lemma gCs_int (i : Fin 4) :
    Integrable (fun x => exp (gCs i x / 1)) (gaussianReal 0 1) := by
  simp only [div_one]
  fin_cases i
  · simpa [gCs] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  · simpa [gCs] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  · simp [gCs]
  · simp [gCs]

example : ∃ z C, IsNash (fun _ => 1) (gaussianReal 0 1) gCs z C ∧
    ¬ (∀ᵐ x ∂(gaussianReal 0 1), ∀ i, C i x = 0) := by
  obtain ⟨z, C, -, h, -⟩ := akn4_equal_existsUnique (gaussianReal 0 1) 1 one_pos gCs
    (fun i => by fin_cases i <;> simp [gCs] <;> fun_prop)
    (fun x => by simp [gCs, Fin.sum_univ_four]) gCs_int
  refine ⟨z, C, h, fun hz => ?_⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hx : ∀ᵐ x ∂(gaussianReal 0 1), x = -z 0 := by
    filter_upwards [hz, h.eq] with x h0 he
    have e := he 0
    have l : Lof (fun _ => 1) C x = 0 := by simp [Lof, h0]
    rw [h0 0, l] at e
    simp [gCs] at e
    linarith
  have ne : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ -z 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
    exact measure_singleton _
  obtain ⟨x, a, b⟩ := (hx.and ne).exists
  exact b a

end AKPD

#print axioms AKPD.akn4_equal_existsUnique
#print axioms AKPD.nash_existsUnique


/-! ## Gate bridge: paper (Q,C) form, no junk values in `IsNash`, and failure of PD at five agents -/

namespace AKGate

open MeasureTheory Real Filter AKPD

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {m : ℕ}
  {δ : Fin (m+1) → ℝ} {Cs C : Fin (m+1) → α → ℝ} {z : Fin (m+1) → ℝ}

lemma Dpos (hδ : ∀ i, 0 < δ i) : 0 < ∑ i, δ i :=
  Finset.sum_pos (fun i _ => hδ i) Finset.univ_nonempty

lemma Dsub (hm1 : 1 ≤ m) (hδ : ∀ i, 0 < δ i) (i : Fin (m+1)) : 0 < (∑ j, δ j) - δ i := by
  have : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have := Finset.single_le_sum (f := δ) (s := Finset.univ.erase i) (fun k _ => (hδ k).le)
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith [hδ j]

lemma sumC (hδ : ∀ i, 0 < δ i) (hz : ∀ x, ∑ i, Cs i x = 0)
    (h : IsNash δ μ Cs z C) : ∀ᵐ x ∂μ, ∑ i, C i x = 0 := by
  filter_upwards [h.eq] with x he
  have hΔ := (Dpos hδ).ne'
  have hL : (∑ i, δ i) * Lof δ C x
      = ∑ j, δ j * log (1 + C j x / ((∑ i, δ i) - δ j)) := by
    unfold Lof; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => he i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at this
  rw [h.zsum, hz x, hL] at this
  linarith

lemma weight_int (hm1 : 1 ≤ m) (hδ : ∀ i, 0 < δ i) (hz : ∀ x, ∑ i, Cs i x = 0)
    (hint : ∀ i, Integrable (fun x => exp (Cs i x / δ i)) μ)
    (h : IsNash δ μ Cs z C) : Integrable (fun x => exp (-Lof δ C x)) μ := by
  have hg : Integrable (fun x => ∑ i, exp (z i / δ i) * exp (Cs i x / δ i)) μ :=
    integrable_finsetSum _ fun i _ => (hint i).const_mul _
  have hL : AEMeasurable (fun x => Lof δ C x) μ := by
    unfold Lof
    refine Finset.aemeasurable_fun_sum _ fun j _ => ?_
    exact (measurable_log.comp_aemeasurable (((h.meas j).div_const _).const_add 1)).const_mul _
  refine hg.mono' hL.neg.exp.aestronglyMeasurable ?_
  filter_upwards [h.eq, h.low, sumC hδ hz h] with x he hl hs
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have : ∃ i, 0 ≤ C i x := by
    by_contra hc
    push Not at hc
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i (_ : i ∈ Finset.univ) => hc i)
    simp [hs] at this
  obtain ⟨i, hi⟩ := this
  have hd := Dsub hm1 hδ i
  have hlog : 0 ≤ log (1 + C i x / ((∑ j, δ j) - δ i)) :=
    log_nonneg (by have := div_nonneg hi hd.le; linarith)
  have key : -Lof δ C x ≤ z i / δ i + Cs i x / δ i := by
    rw [← add_div, le_div_iff₀ (hδ i)]
    nlinarith [he i, mul_nonneg (hδ i).le hlog]
  calc exp (-Lof δ C x) ≤ exp (z i / δ i) * exp (Cs i x / δ i) := by
        rw [← exp_add]; exact exp_le_exp.mpr key
    _ ≤ _ := Finset.single_le_sum
        (f := fun i => exp (z i / δ i) * exp (Cs i x / δ i))
        (fun j _ => by positivity) (Finset.mem_univ i)

/-- Every solution gives the paper's objects: `Q` a probability equivalent to `μ = Q*`, the
market clears, `C_i` bounded, `exp(C_i/δ_i)` in `L¹(Q)`, `E_Q C_i = 0`. -/
theorem paper_form (hm1 : 1 ≤ m) (hδ : ∀ i, 0 < δ i) (hz : ∀ x, ∑ i, Cs i x = 0)
    (hint : ∀ i, Integrable (fun x => exp (Cs i x / δ i)) μ) (h : IsNash δ μ Cs z C) :
    let Q := μ.tilted fun x => -Lof δ C x
    IsProbabilityMeasure Q ∧ Q ≪ μ ∧ μ ≪ Q ∧ (∀ᵐ x ∂μ, ∑ i, C i x = 0) ∧
      (∀ i, Integrable (fun x => exp (C i x / δ i)) Q) ∧ (∀ i, Integrable (C i) Q) ∧
      ∀ i, ∫ x, C i x ∂Q = 0 := by
  intro Q
  have hw := weight_int hm1 hδ hz hint h
  have hp := isProbabilityMeasure_tilted hw
  have hac : Q ≪ μ := tilted_absolutelyContinuous μ (fun x => -Lof δ C x)
  have hb : ∀ i, ∀ᵐ x ∂μ, |C i x| ≤ (m+1) * ∑ j, δ j := by
    intro i
    filter_upwards [h.low, sumC hδ hz h] with x hl hs
    have hΔ := Dpos hδ
    have low : ∀ j, -(∑ k, δ k) ≤ C j x := fun j => by
      have := hl j; have := hδ j; linarith
    have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
    have up : C i x ≤ m * ∑ j, δ j := by
      have h1 := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => low j)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := Finset.sum_erase_add Finset.univ (fun j => C j x) (Finset.mem_univ i)
      simp only [Nat.add_sub_cancel] at h1
      nlinarith
    rw [abs_le]
    constructor
    · have := low i; nlinarith
    · nlinarith
  refine ⟨hp, hac, absolutelyContinuous_tilted hw, sumC hδ hz h, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · refine (integrable_const (exp ((m+1) * (∑ j, δ j) / δ i))).mono'
      (((h.meas i).div_const _).exp.mono_ac hac).aestronglyMeasurable ?_
    filter_upwards [hac.ae_le (hb i)] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans hx) (hδ i).le)
  · refine (integrable_const ((m+1) * ∑ j, δ j)).mono' ((h.meas i).mono_ac hac).aestronglyMeasurable ?_
    filter_upwards [hac.ae_le (hb i)] with x hx
    simpa using hx
  · have : ∫ x, C i x ∂Q = (∫ x, exp (-Lof δ C x) * C i x ∂μ) / (∫ x, exp (-Lof δ C x) ∂μ) := by
      show ∫ x, C i x ∂(μ.tilted fun x => -Lof δ C x) = _
      rw [integral_tilted, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]; ring
    rw [this]; exact h.mean i

theorem not_pd_five : ¬ PD 4 (fun _ => 1/5) := by
  intro h
  have := h ![1/125, 9/50, 9/50, 9/50, 863/250] ![1, -43/100, -43/100, -43/100, 29/100]
    (fun i => by fin_cases i <;> simp)
    (by simp [Fin.sum_univ_five]; norm_num) (by simp [Fin.sum_univ_five]; norm_num)
    (fun e => by simpa using congrFun e 0)
  simp [Fin.sum_univ_five] at this
  norm_num at this

end AKGate

#print axioms AKGate.paper_form
#print axioms AKGate.not_pd_five
