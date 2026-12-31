import Theorem13L

/-!
The six-player assembly with two payments: `{x_d = cd, x_e = c - cd} × W`, `W` stable for the
four-player game with total `1 - c`.  What is left to a theorem is the underpaid step.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.Assembly

open VNM.Shape VNM.Walls2 VNM.Type13L

variable {v : Finset (Fin 6) → ℝ}

/-- Six different players, `T = (X, v, Y, u)`. -/
structure Lab0 (d e X V Y U : Fin 6) : Prop where
  ne : d ≠ e ∧ X ≠ V ∧ X ≠ Y ∧ X ≠ U ∧ V ≠ Y ∧ V ≠ U ∧ Y ≠ U
  out : X ≠ d ∧ X ≠ e ∧ V ≠ d ∧ V ≠ e ∧ Y ≠ d ∧ Y ≠ e ∧ U ≠ d ∧ U ≠ e

variable {d e X V Y U : Fin 6}

lemma Lab0.inj (L : Lab0 d e X V Y U) : Function.Injective (lab4 X V Y U) := by
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, -⟩ := L
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | (simp only [lab4] at h
         exact absurd h (by simp [XV, XY, XU, VY, VU, YU, Ne.symm XV, Ne.symm XY, Ne.symm XU,
           Ne.symm VY, Ne.symm VU, Ne.symm YU]))

lemma Lab0.ne_d (L : Lab0 d e X V Y U) (i : Fin 4) : lab4 X V Y U i ≠ d := by
  obtain ⟨-, Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩ := L
  fin_cases i
  exacts [Xd, Vd, Yd, Ud]

lemma Lab0.ne_e (L : Lab0 d e X V Y U) (i : Fin 4) : lab4 X V Y U i ≠ e := by
  obtain ⟨-, Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩ := L
  fin_cases i
  exacts [Xe, Ve, Ye, Ue]

lemma Lab0.image (L : Lab0 d e X V Y U) :
    (univ : Finset (Fin 4)).image (lab4 X V Y U) = {d, e}ᶜ := by
  refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
  · obtain ⟨j, _, rfl⟩ := mem_image.1 hi
    rw [mem_compl, mem_insert, mem_singleton, not_or]
    exact ⟨L.ne_d j, L.ne_e j⟩
  · rw [card_image_of_injective _ L.inj, card_compl, card_pair L.ne.1]
    rfl

/-- The set. -/
def S6 (d e X V Y U : Fin 6) (cd ce : ℝ) (W4 : Set (Fin 4 → ℝ)) : Set (Fin 6 → ℝ) :=
  {x | x d = cd ∧ x e = ce ∧ x ∘ lab4 X V Y U ∈ W4}

/-- **Assembly.** `under` is the underpaid step. -/
theorem stable (L : Lab0 d e X V Y U) (zero : ∀ i, v {i} = 0) {c cd : ℝ} (cd0 : 0 ≤ cd)
    (ce0 : cd ≤ c) {w : Finset (Fin 4) → ℝ} {W4 : Set (Fin 4 → ℝ)}
    (hw : ∀ P : Finset (Fin 4), P ≠ univ → w P = v (P.image (lab4 X V Y U)))
    (hwu : w univ = 1 - c) (one : v univ = 1)
    (lowk : ∀ s : Fin 4 → ℝ, (∀ j, 0 ≤ s j) → ∑ j, s j < 1 - c →
      ∃ y ∈ W4, ∃ P : Finset (Fin 4), P ≠ univ ∧ P.Nonempty ∧ (∀ j ∈ P, s j < y j) ∧
        ∑ j ∈ P, y j ≤ w P)
    (st : IsStable w W4)
    (under : ∀ z : Fin 6 → ℝ, (∀ i, 0 ≤ z i) →
      z d + z e + ∑ j, z (lab4 X V Y U j) = 1 → (z d < cd ∨ z e < c - cd) →
      1 - c ≤ ∑ j, z (lab4 X V Y U j) →
      ∃ y ∈ W4, ∃ P : Finset (Fin 4), P.Nonempty ∧ (∀ j ∈ P, z (lab4 X V Y U j) < y j) ∧
        (∑ j ∈ P, y j ≤ w P ∨
          (z d < cd ∧ ∑ j ∈ P, y j + cd ≤ v (insert d (P.image (lab4 X V Y U)))) ∨
          (z e < c - cd ∧ ∑ j ∈ P, y j + (c - cd) ≤ v (insert e (P.image (lab4 X V Y U)))))) :
    IsStable v (S6 d e X V Y U cd (c - cd) W4) := by
  have de := L.ne.1
  have inj := L.inj
  have imu := L.image
  have fd := L.ne_d
  have fe := L.ne_e
  set f := lab4 X V Y U with hf
  have split : ∀ g : Fin 6 → ℝ, ∑ i, g i = g d + g e + ∑ j, g (f j) := fun g => by
    have h1 := sum_add_sum_compl ({d, e} : Finset (Fin 6)) g
    rw [← imu, sum_image inj.injOn, sum_pair de] at h1
    linarith
  have imp : ∀ x : Fin 6 → ℝ, x ∈ imputations v ↔ (∑ i, x i = 1 ∧ ∀ i, 0 ≤ x i) := fun x => by
    unfold imputations
    simp only [Set.mem_ofPred_eq, one, zero]
  have wz : ∀ i : Fin 4, w {i} = 0 := fun i => by
    have ne : ({i} : Finset (Fin 4)) ≠ univ := fun h => by
      have k := congrArg Finset.card h
      rw [card_singleton] at k
      exact absurd k (by decide)
    rw [hw _ ne, image_singleton, zero]
  have imp4 : ∀ t : Fin 4 → ℝ, t ∈ imputations w ↔ (∑ j, t j = 1 - c ∧ ∀ j, 0 ≤ t j) :=
    fun t => by
      unfold imputations
      simp only [Set.mem_ofPred_eq, wz, hwu]
  have inW : ∀ x ∈ S6 d e X V Y U cd (c - cd) W4,
      x d = cd ∧ x e = c - cd ∧ ∑ j, x (f j) = 1 - c ∧ ∀ j, 0 ≤ x (f j) := fun x hx => by
    have h := (imp4 _).1 (st.1 hx.2.2)
    exact ⟨hx.1, hx.2.1, h.1, h.2⟩
  have dom4 : ∀ (y : Fin 4 → ℝ) (x z : Fin 6 → ℝ), x ∘ f = y → ∀ P : Finset (Fin 4), P ≠ univ →
      P.Nonempty → ∑ j ∈ P, y j ≤ w P → (∀ j ∈ P, z (f j) < y j) → Dominates v x z := by
    rintro y x z rfl P Pu ne le lt
    refine ⟨P.image f, ne.image f, ?_, fun i hi => ?_⟩
    · rw [sum_image inj.injOn, ← hw P Pu]; exact le
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    exact lt j hj
  have proper : ∀ (y t : Fin 4 → ℝ) (P : Finset (Fin 4)), P.Nonempty → ∑ j ∈ P, y j ≤ w P →
      (∀ j ∈ P, t j < y j) → 1 - c ≤ ∑ j, t j → P ≠ univ := by
    rintro y t P ne le lt tot h
    subst h
    have := sum_lt_sum_of_nonempty ne lt
    linarith
  have ext6 : ∀ s ∈ W4, ∃ x ∈ S6 d e X V Y U cd (c - cd) W4, x d = cd ∧ x e = c - cd ∧
      x ∘ f = s := by
    intro s hs
    obtain ⟨⟨de', XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩⟩ := L
    set x : Fin 6 → ℝ := fun i => if i = d then cd else if i = e then c - cd else
      if i = X then s 0 else if i = V then s 1 else if i = Y then s 2 else s 3 with hx
    have xd : x d = cd := by simp [hx]
    have xe : x e = c - cd := by simp [hx, Ne.symm de]
    have xf : x ∘ f = s := by
      funext j
      fin_cases j
      · show x X = s 0
        simp [hx, Xd, Xe]
      · show x V = s 1
        simp [hx, Vd, Ve, Ne.symm XV]
      · show x Y = s 2
        simp [hx, Yd, Ye, Ne.symm XY, Ne.symm VY]
      · show x U = s 3
        simp [hx, Ud, Ue, Ne.symm XU, Ne.symm VU, Ne.symm YU]
    refine ⟨x, ⟨xd, xe, ?_⟩, xd, xe, xf⟩
    show x ∘ lab4 X V Y U ∈ W4
    rw [← hf, xf]; exact hs
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨xd, xe, tot, nn⟩ := inW x hx
    rw [imp]
    refine ⟨by rw [split, xd, xe, tot]; ring, fun i => ?_⟩
    by_cases id : i = d
    · rw [id, xd]; exact cd0
    by_cases ie : i = e
    · rw [ie, xe]; linarith
    have : i ∈ (univ : Finset (Fin 4)).image f := by
      rw [imu, mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨id, ie⟩
    obtain ⟨j, _, k⟩ := mem_image.1 this
    rw [← k]; exact nn j
  rw [imp] at hz
  constructor
  · rintro zK ⟨x, xK, R, ne, le, lt⟩
    obtain ⟨xd, xe, xtot, xnn⟩ := inW x xK
    obtain ⟨zd, ze, ztot, znn⟩ := inW z zK
    have sub : R ⊆ (univ : Finset (Fin 4)).image f := by
      intro i hi
      rw [imu, mem_compl, mem_insert, mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := lt i hi
        rw [h, xd, zd] at this
        exact lt_irrefl _ this
      · have := lt i hi
        rw [h, xe, ze] at this
        exact lt_irrefl _ this
    obtain ⟨P, -, rfl⟩ := subset_image_iff.1 sub
    have Pne : P.Nonempty := ne.of_image
    have lt4 : ∀ j ∈ P, z (f j) < x (f j) := fun j hj => lt _ (mem_image_of_mem f hj)
    rw [sum_image inj.injOn] at le
    by_cases h : P = univ
    · subst h
      have := sum_lt_sum_of_nonempty Pne lt4
      linarith
    have d4 : Dominates w (x ∘ f) (z ∘ f) :=
      ⟨P, Pne, (hw P h).symm ▸ le, lt4⟩
    exact ((st.2 (z ∘ f) ((imp4 _).2 ⟨ztot, znn⟩)).1 zK.2.2) ⟨x ∘ f, xK.2.2, d4⟩
  · intro nd
    by_contra out
    apply nd
    have zsum := hz.1
    rw [split] at zsum
    have z0 : ∀ j, 0 ≤ z (f j) := fun j => hz.2 _
    have zd0 := hz.2 d
    have ze0 := hz.2 e
    have via4 : ∀ t ∈ imputations w, t ∉ W4 → (∀ j, z (f j) = t j) →
        ∃ x ∈ S6 d e X V Y U cd (c - cd) W4, Dominates v x z := by
      intro t ti tW eq4
      have dm : ∃ y ∈ W4, Dominates w y t := by
        by_contra h
        exact tW ((st.2 t ti).2 h)
      obtain ⟨y, yW, P, ne, le, lt⟩ := dm
      obtain ⟨x, xK, -, -, xf⟩ := ext6 y yW
      have tt := ((imp4 _).1 ti).1
      exact ⟨x, xK, dom4 y x z xf P (proper y t P ne le lt tt.ge) ne le
        fun j hj => (eq4 j).symm ▸ lt j hj⟩
    by_cases low : ∑ j, z (f j) < 1 - c
    · obtain ⟨y, yW, P, Pu, ne, lt, le⟩ := lowk (fun j => z (f j)) z0 low
      obtain ⟨x, xK, -, -, xf⟩ := ext6 y yW
      exact ⟨x, xK, dom4 y x z xf P Pu ne le lt⟩
    · rw [not_lt] at low
      by_cases met : cd ≤ z d ∧ c - cd ≤ z e
      · obtain ⟨o1, o2⟩ := met
        have zd : z d = cd := by linarith
        have ze : z e = c - cd := by linarith
        have tot : ∑ j, z (f j) = 1 - c := by linarith
        have tW : z ∘ f ∉ W4 := fun h => out ⟨zd, ze, h⟩
        exact via4 (z ∘ f) ((imp4 _).2 ⟨tot, z0⟩) tW fun j => rfl
      rw [not_and_or, not_le, not_le] at met
      obtain ⟨y, yW, P, ne, lt, le⟩ := under z hz.2 (by linarith) met low
      obtain ⟨x, xK, xd, xe, xf⟩ := ext6 y yW
      have ev : ∀ j, x (f j) = y j := fun j => congrFun xf j
      have mem : ∀ i ∈ P.image f, z i < x i := fun i hi => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        rw [ev]; exact lt j hj
      have nd' : ∀ k : Fin 6, (∀ j, f j ≠ k) → k ∉ P.image f := fun k h hk => by
        obtain ⟨j, _, e1⟩ := mem_image.1 hk
        exact h j e1
      have sP : ∑ i ∈ P.image f, x i = ∑ j ∈ P, y j := by
        rw [sum_image inj.injOn]; exact sum_congr rfl fun j _ => ev j
      rcases le with le | ⟨h, le⟩ | ⟨h, le⟩
      · exact ⟨x, xK, dom4 y x z xf P (proper y (fun j => z (f j)) P ne le lt low) ne le lt⟩
      · refine ⟨x, xK, insert d (P.image f), insert_nonempty _ _, ?_, fun i hi => ?_⟩
        · rw [sum_insert (nd' d fd), sP, xd]; linarith
        rcases mem_insert.1 hi with h' | h'
        · rw [h', xd]; exact h
        · exact mem i h'
      · refine ⟨x, xK, insert e (P.image f), insert_nonempty _ _, ?_, fun i hi => ?_⟩
        · rw [sum_insert (nd' e fe), sP, xe]; linarith
        rcases mem_insert.1 hi with h' | h'
        · rw [h', xe]; exact h
        · exact mem i h'

end VNM.Assembly

#print axioms VNM.Assembly.stable
