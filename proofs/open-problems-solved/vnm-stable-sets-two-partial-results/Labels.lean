import Types81112

/-!
(5) The labelling of §26.1 exists for every near-equal game of types 8, 11, 12.
(6) The maximum lemma for type 13.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.Types81112

open VNM.Shape VNM.Walls2 VNM.Type13L VNM.LargeNear

variable {v : Finset (Fin 6) → ℝ} {a b ε : ℝ}

/-! ## The three types (strong triples, one of each complementary pair; `types.py`) -/

def T8 : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 5}, {0, 4, 5}, {1, 2, 5},
   {1, 3, 4}, {2, 3, 4}}

def T11 : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 5}, {0, 4, 5}, {1, 2, 4}, {1, 2, 5},
   {1, 3, 5}, {2, 3, 4}}

def T12 : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}, {1, 2, 5}, {1, 3, 5},
   {1, 4, 5}, {2, 3, 4}}

/-- The strong triples of `v` are those of `L`, up to a renaming `s` of the players. -/
def HasType (v : Finset (Fin 6) → ℝ) (L : Finset (Finset (Fin 6))) : Prop :=
  ∃ s : Equiv.Perm (Fin 6), ∀ S : Finset (Fin 6), S.card = 3 → (St v (S.image s) ↔ S ∈ L)

lemma lab_of (L : Finset (Finset (Fin 6))) (h : HasType v L) (d e X V Y U : Fin 6)
    (c : [d, e, X, V, Y, U].Nodup)
    (l : {d, e, X} ∈ L ∧ {d, e, Y} ∈ L ∧ {d, e, U} ∉ L ∧ {d, e, V} ∉ L ∧ {d, X, Y} ∈ L ∧
      {d, U, V} ∈ L) :
    ∃ d e X V Y U, Lab v d e X V Y U := by
  obtain ⟨s, hs⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at c
  obtain ⟨⟨de, dX, dV, dY, dU⟩, ⟨eX, eV, eY, eU⟩, ⟨XV, XY, XU⟩, ⟨VY, VU⟩, YU⟩ := c
  have ne : ∀ i j : Fin 6, i ≠ j → s i ≠ s j := fun i j h e => h (s.injective e)
  have st : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (St v {s i, s j, s k} ↔ {i, j, k} ∈ L) := fun i j k ij ik jk => by
    have := hs {i, j, k} (VNM.Type13.card3 ij ik jk)
    rwa [image_insert, image_insert, image_singleton] at this
  refine ⟨s d, s e, s X, s V, s Y, s U, ?_⟩
  exact
    { ne := ⟨ne _ _ de, ne _ _ XV, ne _ _ XY, ne _ _ XU, ne _ _ VY, ne _ _ VU, ne _ _ YU⟩
      out := ⟨ne _ _ (Ne.symm dX), ne _ _ (Ne.symm eX), ne _ _ (Ne.symm dV), ne _ _ (Ne.symm eV), ne _ _ (Ne.symm dY),
        ne _ _ (Ne.symm eY), ne _ _ (Ne.symm dU), ne _ _ (Ne.symm eU)⟩
      eX := (st _ _ _ de dX eX).2 l.1
      eY := (st _ _ _ de dY eY).2 l.2.1
      eU := fun h => l.2.2.1 ((st _ _ _ de dU eU).1 h)
      eV := fun h => l.2.2.2.1 ((st _ _ _ de dV eV).1 h)
      XY := (st _ _ _ dX dY XY).2 l.2.2.2.2.1
      UV := (st _ _ _ dU dV (Ne.symm VU)).2 l.2.2.2.2.2 }

/-- **(5)** Types 8, 11, 12 have the labelling of §26.1. -/
theorem exists_lab (h : HasType v T8 ∨ HasType v T11 ∨ HasType v T12) :
    ∃ d e X V Y U, Lab v d e X V Y U := by
  rcases h with h | h | h
  · exact lab_of T8 h 1 3 0 5 4 2 (by decide) (by decide)
  · exact lab_of T11 h 0 3 1 5 2 4 (by decide) (by decide)
  · exact lab_of T12 h 2 5 0 4 1 3 (by decide) (by decide)

/-- The old bound `b ≥ 3a/2 + 5ε` gives condition B at every such labelling. -/
lemma worthB_lab {d e X V Y U : Fin 6} (N : Game13 v a b ε) (Lb : Lab v d e X V Y U) :
    WorthB (red4 v d e X V Y U) := by
  have S := N.toSetting
  obtain ⟨cX, cV, cY, cU⟩ := compl4 S Lb.ne Lb.out
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, eX, eY, eU, eV, _,
    _⟩ := Lb
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have sX := S.strong _ (k3 X Xd Xe) eX
  have sY := S.strong _ (k3 Y Yd Ye) eY
  have wU := S.weak _ (k3 U Ud Ue) eU
  have wV := S.weak _ (k3 V Vd Ve) eV
  have pr : ∀ i j : Fin 6, i ≠ j → a - ε ≤ v {i, j} ∧ v {i, j} ≤ a + ε := S.pair
  have c := pr d e de
  have xv := pr X V XV
  have xu := pr X U XU
  have vy := pr V Y VY
  have vu := pr V U VU
  have yu := pr Y U YU
  have a0 := S.a0
  have ε0 := S.ε0
  have ε25 := N.ε25
  have b0 := N.b0
  unfold WorthB E1 E2 E3 E4 red4
  dsimp only
  have key : max 0 (max (max (v {V, Y, U} - v {V, Y} - (1 - v {d, e} - v {X, V, Y}))
        (v {V, Y, U} - v {Y, U} - (1 - v {d, e} - v {X, Y, U})))
      (max (v {X, V, U} - v {X, V} - (1 - v {d, e} - v {X, V, Y}))
        (v {X, V, U} - v {X, U} - (1 - v {d, e} - v {X, Y, U})))) ≤ 4 * ε := by
    rw [cX, cY, cV, cU]
    simp only [max_le_iff]
    refine ⟨by linarith, ⟨by linarith [sX.1, wU.2], by linarith [sX.1, wV.2]⟩,
      by linarith [sY.1, wU.2], by linarith [sY.1, wV.2]⟩
  rw [cV, cU] at key ⊢
  linarith [wU.1, wV.1]

/-- Types 8, 11, 12 under condition B: solvable, `b ≤ 1/5`. -/
theorem solvable_typesB (N : Game13B v a b ε) (b5 : b ≤ 1 / 5)
    (h : HasType v T8 ∨ HasType v T11 ∨ HasType v T12)
    (hB : ∀ d e X V Y U, Lab v d e X V Y U → WorthB (red4 v d e X V Y U)) : Solvable v := by
  obtain ⟨d, e, X, V, Y, U, Lb⟩ := exists_lab h
  have pc := N.toSetting.pair d e Lb.ne.1
  have a0 := N.toSetting.a0
  have ε25 := N.ε25
  exact ⟨_, stable N b5 Lb (hB d e X V Y U Lb) (wd := v {d, e} + a / 100) (by linarith)
    (by linarith [pc.2])⟩

/-- **Every near-equal game of types 8, 11, 12** with `3a/2 + 5ε ≤ b ≤ 1/5` is solvable. -/
theorem solvable_types (N : Game13 v a b ε) (b5 : b ≤ 1 / 5)
    (h : HasType v T8 ∨ HasType v T11 ∨ HasType v T12) : Solvable v :=
  solvable_typesB N.toGame13B b5 h fun _ _ _ _ _ _ Lb => worthB_lab N Lb

/-! ## A game of each type -/

def twL (L : Finset (Finset (Fin 6))) (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1
  else if S.card = 3 then (if S ∈ L then 18 else 2)
  else if S.card = 4 then 19
  else 20

noncomputable def game (L : Finset (Finset (Fin 6))) : Finset (Fin 6) → ℝ :=
  fun S => (twL L S : ℝ) / 20

lemma game_ok (L : Finset (Finset (Fin 6)))
    (add : ∀ S U : Finset (Fin 6), Disjoint S U → twL L S + twL L U ≤ twL L (S ∪ U))
    (cmp : ∀ S : Finset (Fin 6), twL L S + twL L Sᶜ = twL L univ) :
    Game13 (game L) (1 / 20) (1 / 10) 0 ∧ HasType (game L) L := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), twL L S = n → game L S = n / 20 :=
    fun S n h => by unfold game; rw [h]
  have tri : ∀ S : Finset (Fin 6), S.card = 3 →
      game L S = if S ∈ L then 18 / 20 else 2 / 20 := fun S k => by
    split_ifs with z
    · rw [val S 18 (by unfold twL; rw [k]; simp [z])]; norm_num
    · rw [val S 2 (by unfold twL; rw [k]; simp [z])]; norm_num
  have u : twL L univ = 20 := by
    have : (univ : Finset (Fin 6)).card = 6 := by simp
    unfold twL; rw [this]; rfl
  refine ⟨⟨⟨⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩,
    by norm_num⟩, ⟨Equiv.refl _, fun S k => ?_⟩⟩
  · rw [val _ 0 (by unfold twL; rw [card_singleton]; rfl)]; norm_num
  · unfold game
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast add S U dis) (by norm_num)
  · unfold game
    rw [← add_div]
    congr 1
    exact_mod_cast cmp S
  · rw [val univ 20 u]; norm_num
  · rw [val S 1 (by unfold twL; rw [k]; rfl)]; norm_num
  · rw [tri S k]
    split_ifs
    · right; norm_num
    · left; norm_num
  · have : S.image (Equiv.refl (Fin 6)) = S := by
      rw [Equiv.coe_refl, image_id]
    rw [this]
    unfold St
    rw [tri S k]
    split_ifs with c
    · exact iff_of_true (Or.inl (by norm_num)) c
    · refine iff_of_false (fun h => ?_) c
      rcases h with h | h
      · norm_num at h
      · norm_num at h

set_option maxRecDepth 100000 in
lemma ok8 : Game13 (game T8) (1 / 20) (1 / 10) 0 ∧ HasType (game T8) T8 :=
  game_ok T8 (by decide) (by decide)

set_option maxRecDepth 100000 in
lemma ok11 : Game13 (game T11) (1 / 20) (1 / 10) 0 ∧ HasType (game T11) T11 :=
  game_ok T11 (by decide) (by decide)

set_option maxRecDepth 100000 in
lemma ok12 : Game13 (game T12) (1 / 20) (1 / 10) 0 ∧ HasType (game T12) T12 :=
  game_ok T12 (by decide) (by decide)

end VNM.Types81112

namespace VNM.Type13L

open VNM.Walls2 VNM.LargeNear

variable {v : Finset (Fin 6) → ℝ} {a b ε : ℝ}

/-- **(6) The maximum lemma.** In type 13 there are a pair `{d,e}` and an admissible labelling with
`E1, E3 ≤ 0` or `E2, E4 ≤ 0` (at `c = v{d,e}`). -/
theorem max_lemma (N : Game13B v a b ε) (Ds : Design v) :
    ∃ d e X V Y U : Fin 6, VNM.Type13.Lab v d e X V Y U ∧
      ((E1 (red4 v d e X V Y U) ≤ 0 ∧ E3 (red4 v d e X V Y U) ≤ 0) ∨
       (E2 (red4 v d e X V Y U) ≤ 0 ∧ E4 (red4 v d e X V Y U) ≤ 0)) := by
  classical
  have S := N.toSetting
  set F : Finset (Fin 6 × Fin 6 × Fin 6) := univ.filter fun x =>
    x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧ ¬ St v {x.1, x.2.1, x.2.2} with hF
  have ne : F.Nonempty := by
    obtain ⟨X, V, Y, U, Lb, _⟩ := VNM.Type13.labelled S Ds 0 1 (by decide)
    refine ⟨(0, 1, U), ?_⟩
    rw [hF, mem_filter]
    exact ⟨mem_univ _, Lb.ne.1, Lb.out.2.2.2.2.2.2.1.symm, Lb.out.2.2.2.2.2.2.2.symm, Lb.eU⟩
  obtain ⟨⟨d, e, t⟩, mem, top⟩ := exists_max_image F
    (fun x => v {x.1, x.2.1, x.2.2} - v {x.1, x.2.1}) ne
  rw [hF, mem_filter] at mem
  obtain ⟨-, de, dt, et, wk⟩ := mem
  dsimp only at de dt et wk top
  obtain ⟨X, V, Y, U, Lb, _⟩ := VNM.Type13.labelled S Ds d e de
  refine ⟨d, e, X, V, Y, U, Lb, ?_⟩
  obtain ⟨cX, cV, cY, cU⟩ := VNM.Type13L.compl4 S Lb.ne Lb.out
  obtain ⟨⟨_, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, eX, eY, eU, eV, _, _, _,
    _⟩ := Lb
  -- every weak triple with a pair inside is at most the maximum
  have le : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → ¬ St v {i, j, k} →
      v {i, j, k} - v {i, j} ≤ v {d, e, t} - v {d, e} := fun i j k ij ik jk h =>
    top (i, j, k) (by rw [hF, mem_filter]; exact ⟨mem_univ _, ij, ik, jk, h⟩)
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have b1 := N.b1
  have a0 := S.a0
  have a15 := N.a15
  have ε25 := N.ε25
  have ε0 := S.ε0
  have low : ∀ T : Finset (Fin 6), v T ≤ b + ε → ¬ St v T := fun T h s => by
    unfold St at s
    have : b + ε < 1 / 2 := by
      have : ε ≤ a / 25 := ε25
      have : (b : ℝ) + ε ≤ 1 / 4 + 1 / 375 := by linarith
      linarith
    rcases s with s | ⟨s, _⟩ <;> linarith
  have sX := S.strong _ (k3 X Xd Xe) eX
  have sY := S.strong _ (k3 Y Yd Ye) eY
  have wYU : ¬ St v {V, Y, U} := low _ (by rw [cX]; linarith [sX.1])
  have wXV : ¬ St v {X, V, U} := low _ (by rw [cY]; linarith [sY.1])
  -- `t` is `U` or `V`
  have six : ∀ r : Fin 6, r ≠ d → r ≠ e → r = X ∨ r = V ∨ r = Y ∨ r = U := by
    intro r rd re
    have card : ({d, e, X, V, Y, U} : Finset (Fin 6)).card = 6 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_pair YU]
      all_goals simp [de, XV, XY, XU, VY, VU, Xd.symm, Xe.symm, Vd.symm, Ve.symm, Yd.symm, Ye.symm,
        Ud.symm, Ue.symm]
    have all : ({d, e, X, V, Y, U} : Finset (Fin 6)) = univ :=
      eq_univ_of_card _ (by rw [card]; rfl)
    have := mem_univ r
    rw [← all] at this
    simpa [rd, re] using this
  have tUV : t = U ∨ t = V := by
    rcases six t dt.symm et.symm with h | h | h | h
    · exact absurd (h ▸ eX) wk
    · exact Or.inr h
    · exact absurd (h ▸ eY) wk
    · exact Or.inl h
  unfold E1 E2 E3 E4 red4
  dsimp only
  rcases tUV with h | h
  · left
    subst t
    have m1 := le V Y U VY VU YU wYU
    have m3 := le X V U XV XU VU wXV
    exact ⟨by rw [cU]; linarith, by rw [cU]; linarith⟩
  · right
    subst t
    have m2 := le Y U V YU VY.symm VU.symm (by
      have : ({Y, U, V} : Finset (Fin 6)) = {V, Y, U} := by
        ext i; simp only [mem_insert, mem_singleton]; tauto
      rw [this]; exact wYU)
    have m4 := le X U V XU XV VU.symm (by
      have : ({X, U, V} : Finset (Fin 6)) = {X, V, U} := by
        ext i; simp only [mem_insert, mem_singleton]; tauto
      rw [this]; exact wXV)
    have p1 : ({Y, U, V} : Finset (Fin 6)) = {V, Y, U} := by
      ext i; simp only [mem_insert, mem_singleton]; tauto
    have p2 : ({X, U, V} : Finset (Fin 6)) = {X, V, U} := by
      ext i; simp only [mem_insert, mem_singleton]; tauto
    rw [p1] at m2
    rw [p2] at m4
    exact ⟨by rw [cV]; linarith, by rw [cV]; linarith⟩

end VNM.Type13L

#print axioms VNM.Types81112.exists_lab
#print axioms VNM.Types81112.solvable_typesB
#print axioms VNM.Types81112.solvable_types
#print axioms VNM.Types81112.ok8
#print axioms VNM.Types81112.ok11
#print axioms VNM.Types81112.ok12
#print axioms VNM.Type13L.max_lemma
