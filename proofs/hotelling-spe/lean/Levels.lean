import Branch

/-! # The system for the solution and its `y`-derivative; secant slopes -/

open MeasureTheory Set

namespace IA

deriving instance DecidableEq for Iv, Op, Dual, TSt

variable {n : ℕ}

/-- The system for the solution and its derivative in `y`. -/
def tsys (P : Progs n) : Progs (n + n) where
  eq := (tang n P.eq).ops
  eqOut := Fin.addCases (fun i => (tang n P.eq).pm.getD (P.eqOut i) 0)
    (fun i => (tang n P.eq).tm.getD (P.eqOut i) 0)
  cond := []
  condOut := []
  iii := []
  iiiOut := []
  subs := 0

def half (B : BoxData (n + n)) : BoxData n where
  v0 := fun i => B.v0 (Fin.castAdd n i)
  sl := fun i => B.sl (Fin.castAdd n i)
  r := fun i => B.r (Fin.castAdd n i)
  C := fun i j => B.C (Fin.castAdd n i) (Fin.castAdd n j)
  y0 := B.y0
  hy := B.hy
  x0 := B.x0
  hx := B.hx

lemma run_append (d : Nat) : ∀ (a b : List Op) (s : List Dual),
    run d (a ++ b) s = (run d a s).bind (run d b)
  | [], _, _ => rfl
  | op :: a, b, s => by
    simp only [List.cons_append, run]
    split
    · exact run_append d a b _
    · rfl

def restOK {n : ℕ} (P : Progs n) (B : BoxData n) (R0 RP RV : List Dual) : Bool :=
  outsOK R0 P.eqOut && outsOK RP P.eqOut && outsOK RV P.eqOut &&
    krawOK B (fun i => (slot R0 (P.eqOut i)).v) (fun i => (slot RP (P.eqOut i)).g)
      (fun i => (slot RV (P.eqOut i)).g)

lemma eqOK_of_runs {n : ℕ} {P : Progs n} {B : BoxData n} {R0 RP RV : List Dual}
    (h0 : run 0 P.eq (in0 (ptIn B)) = some R0) (hP : run (n + 2) P.eq (in1 (pIn B)) = some RP)
    (hV : run (n + 2) P.eq (in1 (vIn B)) = some RV) (hk : restOK P B R0 RP RV = true) :
    eqOK P B = true := by
  unfold eqOK
  rw [h0, hP, hV]
  exact hk

def outIdxOK (P : Progs n) : Bool :=
  wf (n + 2) P.eq && (List.ofFn fun i => decide (P.eqOut i < n + 2 + P.eq.length)).all id

def lo (u : Fin (n + n) → ℝ) : Fin n → ℝ := fun i => u (Fin.castAdd n i)
def hi (u : Fin (n + n) → ℝ) : Fin n → ℝ := fun i => u (Fin.natAdd n i)

lemma tube_half {B : BoxData (n + n)} {y : ℝ} {u : Fin (n + n) → ℝ} (h : Tube B y u) :
    Tube (half B) y (lo u) := fun i => h (Fin.castAdd n i)

lemma append_lo_hi (u : Fin (n + n) → ℝ) : Fin.append (lo u) (hi u) = u :=
  Fin.append_castAdd_natAdd

lemma tsys_sound (P : Progs n) (hP : outIdxOK P = true) (u : Fin (n + n) → ℝ) (y x : ℝ)
    (hdom : Dom (tsys P).eq (List.ofFn (snoc2 u y x))) (h0 : Fv (tsys P) u y x = 0) :
    Fv P (lo u) y x = 0 ∧ ∀ j, HasDerivAt (fun h => Fv P (lo u + h • hi u) (y + h) x j) 0 0 := by
  rw [outIdxOK, Bool.and_eq_true] at hP
  have hlt : ∀ i, P.eqOut i < n + 2 + P.eq.length := fun i => by
    have := List.all_eq_true.1 hP.2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    simpa using this
  have hd : Dom (tang n P.eq).ops (List.ofFn (snoc2 (Fin.append (lo u) (hi u)) y x)) := by
    rw [append_lo_hi]; exact hdom
  have T := tang_sound n P.eq hP.1 (lo u) (hi u) y x hd
  rw [append_lo_hi] at T
  have z1 : ∀ i, (rrun (tang n P.eq).ops (List.ofFn (snoc2 u y x))).getD
      ((tang n P.eq).pm.getD (P.eqOut i) 0) 0 = 0 := fun i => by
    have := congrFun h0 (Fin.castAdd n i)
    have e : (tsys P).eqOut (Fin.castAdd n i) = (tang n P.eq).pm.getD (P.eqOut i) 0 :=
      by simp only [tsys, Fin.addCases_left]
    unfold Fv evalAt at this
    rw [e] at this
    exact this
  have z2 : ∀ i, (rrun (tang n P.eq).ops (List.ofFn (snoc2 u y x))).getD
      ((tang n P.eq).tm.getD (P.eqOut i) 0) 0 = 0 := fun i => by
    have := congrFun h0 (Fin.natAdd n i)
    have e : (tsys P).eqOut (Fin.natAdd n i) = (tang n P.eq).tm.getD (P.eqOut i) 0 :=
      by simp only [tsys, Fin.addCases_right]
    unfold Fv evalAt at this
    rw [e] at this
    exact this
  refine ⟨funext fun i => ?_, fun j => ?_⟩
  · have := T.val _ (hlt i)
    rw [z1 i] at this
    have e : (lo u + (0:ℝ) • hi u) = lo u := by simp
    simp only [e, add_zero] at this
    exact this.symm
  · have := T.der _ (hlt j)
    rw [z2 j] at this
    exact this

/-- A successful run with gradients shows that the program stays in its domain on the box. -/
lemma Dom_of_grad {m : ℕ} {I : Fin m → Iv} {prog : List Op} {R : List Dual}
    (hr : run m prog (in1 I) = some R) (a : Fin m → ℝ) (ha : ∀ k, (I k).Has (a k)) :
    Dom prog (List.ofFn a) := by
  have hi : Inv (List.ofFn fun _ : Fin m => (0:ℝ)) 0 (in1 I) (List.ofFn fun k (_ : ℝ) => a k) := by
    refine Inv_ofFn _ _ _ _ fun k => ⟨ha k, List.ofFn fun j => if j = k then 1 else 0, ?_, by simp, ?_⟩
    · have : unit m k = List.ofFn fun j : Fin m => if j = k then Iv.pt S else Iv.pt 0 := by
        unfold unit
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp [Fin.ext_iff]
      show HasL (unit m k) _
      rw [this]
      refine HasL_ofFn _ _ fun j => ?_
      split_ifs <;> simp [Iv.Has, Iv.pt]
    · rw [dot_ofFn]
      simpa using hasDerivAt_const (0 : ℝ) (a k)
  have key : ∀ (p : List Op) (Ds R : List Dual) (fs : List (ℝ → ℝ)),
      Inv (List.ofFn fun _ : Fin m => (0:ℝ)) 0 Ds fs → run m p Ds = some R →
      Dom p (fs.map fun f => f 0) := by
    intro p
    induction p with
    | nil => intro _ _ _ _ _; trivial
    | cons op rest ih =>
      intro Ds R fs hI h
      unfold run at h
      split at h
      swap
      · cases h
      rename_i D hD
      have get : ∀ a (x : Dual), Ds[a]? = some x → x.v.Has ((fs.map fun f => f 0).getD a 0) := by
        intro a x hx
        obtain ⟨f, hf, G⟩ := Inv_get hI a x hx
        rw [getD_map fs a f hf 0]; exact G.1
      have od : opDom (fs.map fun f => f 0) op := by
        cases op with
        | inv a =>
          simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hD
          obtain ⟨x, hx, r, hr, -⟩ := hD
          exact (Has_inv hr (get a x hx)).2
        | int k L B =>
          simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hD
          obtain ⟨x, hx, y, hy, w, hw, v, hv, -⟩ := hD
          exact (Has_iJ hv (get k x hx) (get L y hy) (get B w hw)).2
        | _ => trivial
      refine ⟨od, ?_⟩
      have := ih _ R _ (Inv_append hI (step_sound (d := m) (by simp) hI hD)) h
      simpa using this
  have := key prog _ R _ hi hr
  rw [List.map_ofFn] at this
  exact this

/-! ## Secant slopes -/

/-- The linear interval system `J s + J_y = 0` has all its solutions within `ρ` of `m`. -/
def secOK (B : BoxData n) (JV : Fin n → List Iv) (m ρ : Fin n → Int) : Bool :=
  (List.ofFn fun i : Fin n =>
    decide (0 < ρ i) &&
    decide ((isum fun r => (Iv.pt (B.C i r)).mul
        ((isum fun k : Fin n => (gget (JV r) k).mul (Iv.pt (m k))).add (gget (JV r) n))).mag * S
      + (List.ofFn fun j => (mIv B JV i j).mag * ρ j).foldr (· + ·) 0 < ρ i * S)).all id

lemma secant (P : Progs n) (B : BoxData n) (RV : List Dual) (m ρ : Fin n → Int)
    (hV : run (n + 2) P.eq (in1 (vIn B)) = some RV) (hout : outsOK RV P.eqOut = true)
    (hsec : secOK B (fun i => (slot RV (P.eqOut i)).g) m ρ = true)
    (x y1 y2 : ℝ) (hx : InX B x) (h1 : InY B y1) (h2 : InY B y2) (h12 : y1 < y2)
    (a b : Fin n → ℝ) (ha : Tube B y1 a) (hb : Tube B y2 b)
    (fa : Fv P a y1 x = 0) (fb : Fv P b y2 x = 0) (i : Fin n) :
    |(b i - a i) / (y2 - y1) - (m i : ℝ) / S| ≤ (ρ i : ℝ) / S := by
  have hS := S_pos
  have outs : ∀ i, RV[P.eqOut i]? = some (slot RV (P.eqOut i)) := by
    intro i
    refine slot_eq ?_
    have := List.all_eq_true.1 hout _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    simpa using this
  have Hx : (xIv B).Has x := by
    have := Has_add (Has_pt B.x0) (Has_ivPm hx)
    rwa [add_sub_cancel] at this
  set base : Fin (n + 2) → ℝ := snoc2 a y1 x with hbase
  set dir : Fin (n + 2) → ℝ := snoc2 (b - a) (y2 - y1) 0 with hdir
  have hline : ∀ t : ℝ, (fun k => base k + t * dir k)
      = snoc2 (a + t • (b - a)) (y1 + t * (y2 - y1)) x := by
    intro t
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hbase, hdir, snoc2]
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [hbase, hdir, snoc2]
      · simp [hbase, hdir, snoc2]
  have hin : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, (vIn B k).Has (base k + t * dir k) := by
    intro t ht k
    have e1 := congrFun (hline t) k
    have e2 : base k + t * dir k = snoc2 (a + t • (b - a)) (y1 + t * (y2 - y1)) x k := e1
    rw [e2]
    have t0 := ht.1
    have t1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hy : InY B (y1 + t * (y2 - y1)) := by
      unfold InY at h1 h2 ⊢
      rw [abs_le] at h1 h2 ⊢
      have p1 := add_le_add (mul_le_mul_of_nonneg_left h1.1 t1) (mul_le_mul_of_nonneg_left h2.1 t0)
      have p2 := add_le_add (mul_le_mul_of_nonneg_left h1.2 t1) (mul_le_mul_of_nonneg_left h2.2 t0)
      constructor <;> linarith
    have Hy : (yIv B).Has (y1 + t * (y2 - y1)) := by
      have := Has_add (Has_pt B.y0) (Has_ivPm hy)
      rwa [add_sub_cancel] at this
    refine Has_snoc2 (fun j => ?_) Hy Hx k
    have tube : |(a + t • (b - a)) j - cen B (y1 + t * (y2 - y1)) j| ≤ rad B j := by
      have q1 := abs_le.1 (ha j)
      have q2 := abs_le.1 (hb j)
      have e : (a + t • (b - a)) j - cen B (y1 + t * (y2 - y1)) j
          = (1 - t) * (a j - cen B y1 j) + t * (b j - cen B y2 j) := by
        simp only [cen, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [e, abs_le]
      have p1 := add_le_add (mul_le_mul_of_nonneg_left q1.1 t1) (mul_le_mul_of_nonneg_left q2.1 t0)
      have p2 := add_le_add (mul_le_mul_of_nonneg_left q1.2 t1) (mul_le_mul_of_nonneg_left q2.2 t0)
      constructor <;> linarith
    have Hp : (pIv B j).Has (cen B (y1 + t * (y2 - y1)) j) :=
      Has_add (Has_pt _) (Has_mul (Has_pt _) (Has_ivPm hy))
    have := Has_add Hp (Has_ivPm tube)
    rwa [add_sub_cancel] at this
  have mvt : ∀ j : Fin n, ∃ g : List ℝ, HasL (slot RV (P.eqOut j)).g g ∧ g.length = n + 2 ∧
      dot g (List.ofFn dir) = 0 := by
    intro j
    set f : ℝ → ℝ := fun t =>
      (rrun P.eq (List.ofFn fun k => base k + t * dir k)).getD (P.eqOut j) 0 with hf
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ g : List ℝ, HasL (slot RV (P.eqOut j)).g g ∧
        g.length = n + 2 ∧ HasDerivAt f (dot g (List.ofFn dir)) t := fun t ht =>
      grad_sound hV (outs j) base dir t (hin t ht)
    choose! g hg hl hd' using hd
    obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f (fun t => dot (g t) (List.ofFn dir))
      zero_lt_one (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd' t (Ioo_subset_Icc_self ht))
    refine ⟨g t, hg t (Ioo_subset_Icc_self ht), hl t (Ioo_subset_Icc_self ht), ?_⟩
    have f1 : f 1 = 0 := by
      have e := congrFun fb j
      simp only [hf, hline, one_mul]
      have a1 : a + (1:ℝ) • (b - a) = b := by rw [one_smul]; abel
      have a2 : y1 + (y2 - y1) = y2 := by ring
      rw [a1, a2]
      exact e
    have f0 : f 0 = 0 := by
      have e := congrFun fa j
      simp only [hf, hline, zero_mul, add_zero, zero_smul]
      exact e
    rw [f1, f0] at heq
    simpa using heq
  choose g hg hl h0 using mvt
  set J : Fin n → Fin n → ℝ := fun r k => (g r).getD k 0 with hJ
  set Jy : Fin n → ℝ := fun r => (g r).getD n 0 with hJy
  set Δ : ℝ := y2 - y1 with hΔ
  have hΔ0 : Δ ≠ 0 := by have : 0 < Δ := by linarith
                         exact this.ne'
  set s : Fin n → ℝ := fun k => (b k - a k) / Δ with hs
  have lin : ∀ r, ∑ k, J r k * s k + Jy r = 0 := by
    intro r
    have e := h0 r
    rw [ofFn_getD (g r) (hl r), dot_ofFn, sum_snoc2] at e
    simp only [Pi.sub_apply, mul_zero, add_zero] at e
    have : ∑ k, J r k * s k = (∑ k : Fin n, (g r).getD k 0 * (b k - a k)) / Δ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by simp only [hJ, hs]; ring
    rw [this, hJy]
    field_simp
    linarith
  set C : Fin n → Fin n → ℝ := fun i r => (B.C i r : ℝ) / S with hC
  set mm : Fin n → ℝ := fun k => (m k : ℝ) / S with hmm
  set M : Fin n → Fin n → ℝ := fun i j =>
    ((mIv B (fun r => (slot RV (P.eqOut r)).g) i j).mag : ℝ) / S with hM
  set E : Fin n → ℝ := fun i => (((isum fun r => (Iv.pt (B.C i r)).mul
        ((isum fun k : Fin n => (gget (slot RV (P.eqOut r)).g k).mul (Iv.pt (m k))).add
          (gget (slot RV (P.eqOut r)).g n))).mag : Int) : ℝ) / S with hE
  have HC : ∀ i r, (Iv.pt (B.C i r)).Has (C i r) := fun i r => Has_pt _
  have Hg : ∀ r k, (gget (slot RV (P.eqOut r)).g k).Has ((g r).getD k 0) :=
    fun r k => HasL_getD (hg r) k
  have hEb : ∀ i, |∑ r, C i r * (∑ k, J r k * mm k + Jy r)| ≤ E i := by
    intro i
    refine Has_mag (Has_isum _ _ fun r => Has_mul (HC i r) (Has_add ?_ (Hg r n)))
    exact Has_isum _ _ fun k => Has_mul (Hg r k) (Has_pt _)
  have hMb : ∀ i j, |(if i = j then (1:ℝ) else 0) - ∑ r, C i r * J r j| ≤ M i j := by
    intro i j
    refine Has_mag (Has_sub ?_ (Has_isum _ _ fun r => Has_mul (HC i r) (Hg r j)))
    split_ifs
    · simpa using Has_int 1
    · simp [Iv.Has, Iv.pt]
  have hfold : ∀ {k : ℕ} (f : Fin k → Int), ((List.ofFn f).foldr (· + ·) 0 : Int) = ∑ j, f j := by
    intro k f; rw [← List.sum_ofFn]; rfl
  have ok : ∀ i, 0 < ρ i ∧ E i + ∑ j, M i j * ((ρ j : ℝ) / S) < (ρ i : ℝ) / S := by
    intro i
    have := List.all_eq_true.1 hsec _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [id_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨p, q⟩ := this
    refine ⟨p, ?_⟩
    rw [hfold] at q
    set e0 := (isum fun r => (Iv.pt (B.C i r)).mul
        ((isum fun k : Fin n => (gget (slot RV (P.eqOut r)).g k).mul (Iv.pt (m k))).add
          (gget (slot RV (P.eqOut r)).g n))).mag with he0
    set mg : Fin n → Int := fun j => (mIv B (fun r => (slot RV (P.eqOut r)).g) i j).mag with hmg
    have h2 : (e0 : ℝ) * S + ∑ j, (mg j : ℝ) * ρ j < ρ i * S := by exact_mod_cast q
    have e1 : E i + ∑ j, M i j * ((ρ j : ℝ) / S)
        = ((e0 : ℝ) * S + ∑ j, (mg j : ℝ) * ρ j) / (S * S) := by
      rw [add_div, Finset.sum_div]
      congr 1
      · simp only [hE, ← he0]; rw [mul_div_mul_right _ _ S_ne]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hM, hmg]
        rw [div_mul_div_comm]
    have e2 : (ρ i : ℝ) / S = (ρ i : ℝ) * S / (S * S) := by rw [mul_div_mul_right _ _ S_ne]
    rw [e1, e2]
    exact div_lt_div_of_pos_right h2 (mul_pos hS hS)
  set rr : Fin n → ℝ := fun i => (ρ i : ℝ) / S with hrr
  have rr0 : ∀ i, 0 < rr i := fun i => div_pos (by exact_mod_cast (ok i).1) hS
  set l : ℝ := ‖fun i => (s i - mm i) / rr i‖ with hl'
  have dle : ∀ j, |s j - mm j| ≤ l * rr j := by
    intro j
    have := norm_le_pi_norm (fun i => (s i - mm i) / rr i) j
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (rr0 j), div_le_iff₀ (rr0 j)] at this
    exact this
  have bnd : ∀ i, |s i - mm i| ≤ E i + l * ∑ j, M i j * rr j := by
    intro i
    have id : s i - mm i = ∑ j, ((if i = j then (1:ℝ) else 0) - ∑ r, C i r * J r j) * (s j - mm j)
        - ∑ r, C i r * (∑ k, J r k * mm k + Jy r) := by
      have h1 : ∑ j, ((if i = j then (1:ℝ) else 0) - ∑ r, C i r * J r j) * (s j - mm j)
          = (s i - mm i) - ∑ r, C i r * (∑ j, J r j * (s j - mm j)) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ r, C i r * (∑ j, J r j * (s j - mm j))
          = - ∑ r, C i r * (∑ k, J r k * mm k + Jy r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have : ∑ j, J r j * (s j - mm j) = -(∑ k, J r k * mm k + Jy r) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          have := lin r; linarith
        rw [this]; ring
      rw [h1, h2]; ring
    rw [id]
    refine le_trans (abs_sub _ _) ?_
    rw [add_comm (E i)]
    refine add_le_add ?_ (hEb i)
    rw [Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    calc _ ≤ M i j * (l * rr j) := mul_le_mul (hMb i j) (dle j) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hMb i j))
      _ = l * (M i j * rr j) := by ring
  have l1 : l ≤ 1 := by
    by_contra hc
    have hc : 1 < l := not_le.1 hc
    have : l < l := by
      refine (pi_norm_lt_iff (by linarith)).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (rr0 i), div_lt_iff₀ (rr0 i)]
      have h1 := (ok i).2
      have q0 : 0 ≤ ∑ j, M i j * rr j := Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_trans (abs_nonneg _) (hMb i j)) (rr0 j).le
      have e0 : 0 ≤ E i := le_trans (abs_nonneg _) (hEb i)
      have h1' : E i + ∑ j, M i j * rr j < rr i := h1
      have := bnd i
      nlinarith [mul_lt_mul_of_pos_left h1' (show 0 < l by linarith),
        mul_le_mul_of_nonneg_right hc.le e0]
    exact lt_irrefl _ this
  have := le_trans (dle i) (mul_le_of_le_one_left (rr0 i).le l1)
  exact this

end IA

#print axioms IA.secant
#print axioms IA.tsys_sound
