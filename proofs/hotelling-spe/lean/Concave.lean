import Levels

/-! # Concavity of the deviator's profit along the solution branch, and the stationary point -/

open Set

namespace IA

variable {n : ℕ}

noncomputable def yLo (B : BoxData n) : ℝ := ((B.y0 : ℝ) - B.hy) / S
noncomputable def yHi (B : BoxData n) : ℝ := ((B.y0 : ℝ) + B.hy) / S

lemma InY_iff (B : BoxData n) (y : ℝ) : InY B y ↔ y ∈ Icc (yLo B) (yHi B) := by
  unfold InY yLo yHi
  rw [abs_le, mem_Icc, sub_div, add_div]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- A function with derivative `f'` on `[a, b]`, `f'` decreasing. -/
structure Piece (a b : ℝ) (f f' : ℝ → ℝ) : Prop where
  le : a ≤ b
  der : ∀ y ∈ Icc a b, HasDerivWithinAt f (f' y) (Icc a b) y
  anti : AntitoneOn f' (Icc a b)

lemma Piece.glue {a b c : ℝ} {f f' g g' : ℝ → ℝ} (P : Piece a b f f') (Q : Piece b c g g')
    (h0 : f b = g b) (h1 : f' b = g' b) :
    Piece a c (fun y => if y ≤ b then f y else g y) (fun y => if y ≤ b then f' y else g' y) := by
  have ab := P.le
  have bc := Q.le
  set F : ℝ → ℝ := fun y => if y ≤ b then f y else g y with hF
  set F' : ℝ → ℝ := fun y => if y ≤ b then f' y else g' y with hF'
  have eL : ∀ y ∈ Icc a b, F y = f y ∧ F' y = f' y := fun y hy => by
    simp [hF, hF', hy.2]
  have eR : ∀ y ∈ Icc b c, F y = g y ∧ F' y = g' y := fun y hy => by
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; simp [hF, hF', h0, h1]
    · simp [hF, hF', not_le.2 h]
  have dL : ∀ y ∈ Icc a b, HasDerivWithinAt F (F' y) (Icc a b) y := fun y hy => by
    rw [(eL y hy).2]
    exact (P.der y hy).congr (fun z hz => (eL z hz).1) (eL y hy).1
  have dR : ∀ y ∈ Icc b c, HasDerivWithinAt F (F' y) (Icc b c) y := fun y hy => by
    rw [(eR y hy).2]
    exact (Q.der y hy).congr (fun z hz => (eR z hz).1) (eR y hy).1
  refine ⟨ab.trans bc, fun y hy => ?_, ?_⟩
  · have U : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc ab bc).symm
    have outside : ∀ (s : Set ℝ), IsClosed s → y ∉ s → HasDerivWithinAt F (F' y) s y :=
      fun s hs h => hasDerivWithinAt_iff_hasFDerivWithinAt.2
        (HasFDerivWithinAt.of_notMem_closure (by rwa [hs.closure_eq]))
    rw [U]
    refine HasDerivWithinAt.union ?_ ?_
    · by_cases h : y ∈ Icc a b
      · exact dL y h
      · exact outside _ isClosed_Icc h
    · by_cases h : y ∈ Icc b c
      · exact dR y h
      · exact outside _ isClosed_Icc h
  · have aL : AntitoneOn F' (Icc a b) := fun u hu v hv h => by
      rw [(eL u hu).2, (eL v hv).2]; exact P.anti hu hv h
    have aR : AntitoneOn F' (Icc b c) := fun u hu v hv h => by
      rw [(eR u hu).2, (eR v hv).2]; exact Q.anti hu hv h
    rw [← Icc_union_Icc_eq_Icc ab bc]
    exact aL.union_right aR (isGreatest_Icc ab) (isLeast_Icc bc)

/-- A stationary point of a concave piece is its maximum. -/
lemma Piece.le_stationary {a b x : ℝ} {f f' : ℝ → ℝ} (P : Piece a b f f') (hx : x ∈ Icc a b)
    (h0 : f' x = 0) {y : ℝ} (hy : y ∈ Icc a b) : f y ≤ f x := by
  have cont : ContinuousOn f (Icc a b) := fun z hz => (P.der z hz).continuousWithinAt
  have der : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → u < v → ∃ z ∈ Ioo u v, f' z = (f v - f u) / (v - u) := by
    intro u v hu hv h
    refine exists_hasDerivAt_eq_slope f f' h (cont.mono (Icc_subset_Icc hu.1 hv.2)) fun z hz => ?_
    have z1 : a < z := lt_of_le_of_lt hu.1 hz.1
    have z2 : z < b := lt_of_lt_of_le hz.2 hv.2
    exact (P.der z ⟨z1.le, z2.le⟩).hasDerivAt (Icc_mem_nhds z1 z2)
  rcases lt_trichotomy y x with h | h | h
  · obtain ⟨z, hz, e⟩ := der y x hy hx h
    have hz' : z ∈ Icc a b := ⟨le_trans hy.1 hz.1.le, le_trans hz.2.le hx.2⟩
    have := P.anti hz' hx hz.2.le
    rw [h0, e, le_div_iff₀ (by linarith)] at this
    linarith
  · rw [h]
  · obtain ⟨z, hz, e⟩ := der x y hx hy h
    have hz' : z ∈ Icc a b := ⟨le_trans hx.1 hz.1.le, le_trans hz.2.le hy.2⟩
    have := P.anti hx hz' hz.1.le
    rw [h0, e, div_le_iff₀ (by linarith)] at this
    linarith

/-! ## One box -/

/-- The chosen solution at `(y, x)`. -/
noncomputable def sol (P : Progs n) (B : BoxData n) (x y : ℝ) : Fin n → ℝ :=
  Classical.epsilon fun v => Tube B y v ∧ Fv P v y x = 0

lemma sol_spec {P : Progs n} {B : BoxData n} (h : eqOK P B = true) {x y : ℝ} (hx : InX B x)
    (hy : InY B y) : Tube B y (sol P B x y) ∧ Fv P (sol P B x y) y x = 0 := by
  obtain ⟨C, M, e, K⟩ := kraw_of_eqOK P B h
  exact Classical.epsilon_spec (K y x hy hx).exists_unique.exists

lemma sol_unique {P : Progs n} {B : BoxData n} (h : eqOK P B = true) {x y : ℝ} (hx : InX B x)
    (hy : InY B y) {v : Fin n → ℝ} (ht : Tube B y v) (h0 : Fv P v y x = 0) : v = sol P B x y := by
  obtain ⟨C, M, e, K⟩ := kraw_of_eqOK P B h
  exact (K y x hy hx).exists_unique.unique ⟨ht, h0⟩ (sol_spec h hx hy)

/-- What the kernel checks for one box of the window. -/
structure BoxOK (P : Progs n) (B : BoxData (n + n)) (i : Fin n) : Prop where
  idx : outIdxOK P = true
  one : eqOK P (half B) = true
  two : eqOK (tsys P) B = true
  hy : 0 ≤ B.hy
  sec : ∃ (RV : List Dual) (m ρ : Fin (n + n) → Int),
    run (n + n + 2) (tsys P).eq (in1 (vIn B)) = some RV ∧ outsOK RV (tsys P).eqOut = true ∧
    secOK B (fun k => (slot RV ((tsys P).eqOut k)).g) m ρ = true ∧
    m (Fin.natAdd n i) + ρ (Fin.natAdd n i) < 0

/-- The two halves of the level-2 solution: the level-1 solution and its derivative. -/
lemma two_sound {P : Progs n} {B : BoxData (n + n)} (idx : outIdxOK P = true)
    (one : eqOK P (half B) = true) (two : eqOK (tsys P) B = true) {x y : ℝ}
    (hx : InX B x) (hy : InY B y) :
    lo (sol (tsys P) B x y) = sol P (half B) x y ∧
    ∀ j, HasDerivAt (fun h => Fv P (lo (sol (tsys P) B x y) + h • hi (sol (tsys P) B x y))
      (y + h) x j) 0 0 := by
  have s := sol_spec two hx hy
  obtain ⟨C, M, e, K⟩ := kraw_of_eqOK (tsys P) B two
  have hV : ∃ RV, run (n + n + 2) (tsys P).eq (in1 (vIn B)) = some RV := by
    have h := two
    unfold eqOK at h
    split at h
    · rename_i R0 RP RV h0 hP hV
      exact ⟨RV, hV⟩
    · cases h
  obtain ⟨RV, hV⟩ := hV
  have Hy : (yIv B).Has y := by
    have := Has_add (Has_pt B.y0) (Has_ivPm hy); rwa [add_sub_cancel] at this
  have Hx : (xIv B).Has x := by
    have := Has_add (Has_pt B.x0) (Has_ivPm hx); rwa [add_sub_cancel] at this
  have Hv : ∀ k, (vIv B k).Has (sol (tsys P) B x y k) := by
    intro k
    have Hp : (pIv B k).Has (cen B y k) := Has_add (Has_pt _) (Has_mul (Has_pt _) (Has_ivPm hy))
    have := Has_add Hp (Has_ivPm (s.1 k))
    rwa [add_sub_cancel] at this
  have dom : Dom (tsys P).eq (List.ofFn (snoc2 (sol (tsys P) B x y) y x)) :=
    Dom_of_grad hV _ (Has_snoc2 Hv Hy Hx)
  have t := tsys_sound P idx _ y x dom s.2
  exact ⟨sol_unique one (x := x) (y := y) hx hy (tube_half s.1) t.1, t.2⟩

/-- The profit (coordinate `i`) along the branch of one box, and its derivative. -/
lemma piece_of_box {P : Progs n} {B : BoxData (n + n)} {i : Fin n} (ok : BoxOK P B i) {x : ℝ}
    (hx : InX B x) :
    Piece (yLo B) (yHi B) (fun y => sol P (half B) x y i)
      (fun y => sol (tsys P) B x y (Fin.natAdd n i)) := by
  have hS := S_pos
  have le : yLo B ≤ yHi B := by
    unfold yLo yHi
    refine div_le_div_of_nonneg_right ?_ hS.le
    have : (0 : ℝ) ≤ B.hy := by exact_mod_cast ok.hy
    linarith
  have setY : {y | InY B y} = Icc (yLo B) (yHi B) := by ext y; exact InY_iff B y
  refine ⟨le, fun y hy => ?_, ?_⟩
  · have hy' := (InY_iff B y).2 hy
    obtain ⟨C, M, e, K⟩ := kraw_of_eqOK P (half B) ok.one
    have := branch_deriv (P := P) (B := half B) (x := x) (z := fun y => sol P (half B) x y)
      (fun y hy => K y x hy hx) (fun y hy => sol_spec ok.one (x := x) (y := y) hx hy) y hy'
      (hi (sol (tsys P) B x y))
      (fun j => by
        have t := two_sound ok.idx ok.one ok.two hx hy'
        rw [t.1] at t
        exact t.2 j) i
    change HasDerivWithinAt _ _ {y | InY B y} y at this
    rw [setY] at this
    exact this
  · obtain ⟨RV, m, ρ, hV, ho, hs, hneg⟩ := ok.sec
    intro u hu v hv huv
    rcases eq_or_lt_of_le huv with h | h
    · rw [h]
    have hu' := (InY_iff B u).2 hu
    have hv' := (InY_iff B v).2 hv
    have su := sol_spec ok.two hx hu'
    have sv := sol_spec ok.two hx hv'
    have := secant (tsys P) B RV m ρ hV ho hs x u v hx hu' hv' h _ _ su.1 sv.1 su.2 sv.2
      (Fin.natAdd n i)
    have hneg' : (m (Fin.natAdd n i) : ℝ) / S + (ρ (Fin.natAdd n i) : ℝ) / S < 0 := by
      rw [← add_div]
      exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) hS
    have h2 := (abs_le.1 this).2
    have h3 : (sol (tsys P) B x v (Fin.natAdd n i) - sol (tsys P) B x u (Fin.natAdd n i))
        / (v - u) < 0 := by linarith
    rw [div_neg_iff] at h3
    rcases h3 with ⟨-, h4⟩ | ⟨h4, -⟩
    · linarith
    · exact (sub_neg.1 h4).le

end IA

#print axioms IA.piece_of_box
#print axioms IA.Piece.le_stationary
#print axioms IA.Piece.glue
