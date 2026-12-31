import SmallPairs
import WallsU

/-! Small pairs, case IIIb (EXISTENCE, Appendix AA, section 4), and the theorem without type 13. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.SmallPairs

open VNM.Shape VNM.WallsU VNM.ThmK VNM.Assembly VNM.ClassZ VNM.NearEqualAll VNM.LargeNear
  VNM.Types81112
open VNM.Type13L (lab4)

/-- `Assembly.stable` with the raising step stated through `v` itself, so that the whole of `T`
may be the dominating coalition. -/
theorem stableV {v : Finset (Fin 6) → ℝ} {d e X V Y U : Fin 6} (L : Lab0 d e X V Y U)
    (zero : ∀ i, v {i} = 0) {c : ℝ} (c0 : 0 ≤ c)
    {w : Finset (Fin 4) → ℝ} {W4 : Set (Fin 4 → ℝ)}
    (hw : ∀ P : Finset (Fin 4), P ≠ univ → w P = v (P.image (lab4 X V Y U)))
    (hwu : w univ = 1 - c) (one : v univ = 1) (st : IsStable w W4)
    (eff : 1 - c ≤ v (univ.image (lab4 X V Y U)))
    (under : ∀ z : Fin 6 → ℝ, (∀ i, 0 ≤ z i) →
      z d + z e + ∑ j, z (lab4 X V Y U j) = 1 → z d < c →
      1 - c ≤ ∑ j, z (lab4 X V Y U j) →
      ∃ y ∈ W4, ∃ P : Finset (Fin 4), P.Nonempty ∧ (∀ j ∈ P, z (lab4 X V Y U j) < y j) ∧
        ∑ j ∈ P, y j + c ≤ v (insert d (P.image (lab4 X V Y U)))) :
    IsStable v (S6 d e X V Y U c (c - c) W4) := by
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
  have inW : ∀ x ∈ S6 d e X V Y U c (c - c) W4,
      x d = c ∧ x e = c - c ∧ ∑ j, x (f j) = 1 - c ∧ ∀ j, 0 ≤ x (f j) := fun x hx => by
    have h := (imp4 _).1 (st.1 hx.2.2)
    exact ⟨hx.1, hx.2.1, h.1, h.2⟩
  have dom4 : ∀ (y : Fin 4 → ℝ) (x z : Fin 6 → ℝ), x ∘ f = y → ∀ P : Finset (Fin 4),
      P.Nonempty → ∑ j ∈ P, y j ≤ v (P.image f) → (∀ j ∈ P, z (f j) < y j) → Dominates v x z := by
    rintro y x z rfl P ne le lt
    refine ⟨P.image f, ne.image f, ?_, fun i hi => ?_⟩
    · rw [sum_image inj.injOn]; exact le
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    exact lt j hj
  have proper : ∀ (y t : Fin 4 → ℝ) (P : Finset (Fin 4)), P.Nonempty →
      (∀ j ∈ P, t j < y j) → ∑ j, y j ≤ ∑ j, t j → P ≠ univ := by
    rintro y t P ne lt tot h
    subst h
    have := sum_lt_sum_of_nonempty ne lt
    linarith
  have ext6 : ∀ s ∈ W4, ∃ x ∈ S6 d e X V Y U c (c - c) W4, x d = c ∧ x e = c - c ∧
      x ∘ f = s := by
    intro s hs
    obtain ⟨⟨de', XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩⟩ := L
    set x : Fin 6 → ℝ := fun i => if i = d then c else if i = e then c - c else
      if i = X then s 0 else if i = V then s 1 else if i = Y then s 2 else s 3 with hx
    have xd : x d = c := by simp [hx]
    have xe : x e = c - c := by simp [hx, Ne.symm de]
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
  have dm4 : ∀ t ∈ imputations w, t ∉ W4 → ∃ y ∈ W4, ∃ P : Finset (Fin 4), P.Nonempty ∧
      (∀ j ∈ P, t j < y j) ∧ ∑ j ∈ P, y j ≤ v (P.image f) := by
    intro t ti tW
    have dm : ∃ y ∈ W4, Dominates w y t := by
      by_contra h
      exact tW ((st.2 t ti).2 h)
    obtain ⟨y, yW, P, ne, le, lt⟩ := dm
    have yt := ((imp4 _).1 (st.1 yW)).1
    have tt := ((imp4 _).1 ti).1
    have Pu := proper y t P ne lt (by rw [yt, tt])
    exact ⟨y, yW, P, ne, lt, by rw [← hw P Pu]; exact le⟩
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨xd, xe, tot, nn⟩ := inW x hx
    rw [imp]
    refine ⟨by rw [split, xd, xe, tot]; ring, fun i => ?_⟩
    by_cases id : i = d
    · rw [id, xd]; exact c0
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
    by_cases low : ∑ j, z (f j) < 1 - c
    · set δ := (1 - c - ∑ j, z (f j)) / 4 with hδ
      have δ0 : 0 < δ := by rw [hδ]; linarith
      set t : Fin 4 → ℝ := fun j => z (f j) + δ with ht
      have ts : ∑ j, t j = 1 - c := by
        rw [ht, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, hδ]
        simp only [nsmul_eq_mul]
        push_cast
        ring
      have ti : t ∈ imputations w := (imp4 _).2 ⟨ts, fun j => by
        have := z0 j
        show 0 ≤ z (f j) + δ
        linarith⟩
      have lt : ∀ j, z (f j) < t j := fun j => by
        show z (f j) < z (f j) + δ
        linarith
      by_cases tW : t ∈ W4
      · obtain ⟨x, xK, -, -, xf⟩ := ext6 t tW
        refine ⟨x, xK, dom4 t x z xf univ univ_nonempty ?_ (fun j _ => lt j)⟩
        rw [ts]; exact eff
      · obtain ⟨y, yW, P, ne, lt', le⟩ := dm4 t ti tW
        obtain ⟨x, xK, -, -, xf⟩ := ext6 y yW
        exact ⟨x, xK, dom4 y x z xf P ne le (fun j hj => (lt j).trans (lt' j hj))⟩
    rw [not_lt] at low
    by_cases met : c ≤ z d
    · have zd : z d = c := by linarith
      have ze : z e = c - c := by linarith
      have tot : ∑ j, z (f j) = 1 - c := by linarith
      have tW : z ∘ f ∉ W4 := fun h => out ⟨zd, ze, h⟩
      obtain ⟨y, yW, P, ne, lt, le⟩ := dm4 (z ∘ f) ((imp4 _).2 ⟨tot, z0⟩) tW
      obtain ⟨x, xK, -, -, xf⟩ := ext6 y yW
      exact ⟨x, xK, dom4 y x z xf P ne le lt⟩
    rw [not_le] at met
    obtain ⟨y, yW, P, ne, lt, le⟩ := under z hz.2 (by linarith) met low
    obtain ⟨x, xK, xd, xe, xf⟩ := ext6 y yW
    have ev : ∀ j, x (f j) = y j := fun j => congrFun xf j
    have mem : ∀ i ∈ P.image f, z i < x i := fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      rw [ev]; exact lt j hj
    have nd' : d ∉ P.image f := fun hk => by
      obtain ⟨j, _, e1⟩ := mem_image.1 hk
      exact fd j e1
    have sP : ∑ i ∈ P.image f, x i = ∑ j ∈ P, y j := by
      rw [sum_image inj.injOn]; exact sum_congr rfl fun j _ => ev j
    refine ⟨x, xK, insert d (P.image f), insert_nonempty _ _, ?_, fun i hi => ?_⟩
    · rw [sum_insert nd', sP, xd]; linarith
    rcases mem_insert.1 hi with h' | h'
    · rw [h', xd]; exact met
    · exact mem i h'

variable {v : Finset (Fin 6) → ℝ} {β : ℝ}

/-- **Case IIIb.** -/
lemma caseIIIb (H : Small v β) : CaseIIIb v := by
  intro d e X V Y U Lb hlt
  have b := H.b6
  have b00 := b0 H
  obtain ⟨de, XVn, XYn, XUn, VYn, VUn, YUn⟩ := Lb.ne
  obtain ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩ := Lb.out
  have L : Lab0 d e X V Y U := ⟨Lb.ne, Lb.out⟩
  have comp : ∀ a b c x y z : Fin 6, a ≠ b → a ≠ c → b ≠ c → x ≠ y → x ≠ z → y ≠ z →
      a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z → c ≠ x → c ≠ y → c ≠ z →
      ({a, b, c} : Finset (Fin 6)) = ({x, y, z} : Finset (Fin 6))ᶜ := by
    intro a b c x y z ab ac bc xy xz yz ax ay az bx by' bz cx cy cz
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simp only [mem_insert, mem_singleton] at ht
      rw [mem_compl, mem_insert, mem_insert, mem_singleton, not_or, not_or]
      rcases ht with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›⟩
    · rw [card_compl, card3 xy xz yz, card3 ab ac bc]; rfl
  have k3 : ({X, V, U} : Finset (Fin 6)) = ({d, e, Y} : Finset (Fin 6))ᶜ :=
    comp X V U d e Y XVn XUn VUn de Yd.symm Ye.symm Xd Xe XYn Vd Ve VYn Ud Ue YUn.symm
  have k0 : ({V, Y, U} : Finset (Fin 6)) = ({d, e, X} : Finset (Fin 6))ᶜ :=
    comp V Y U d e X VYn VUn YUn de Xd.symm Xe.symm Vd Ve XVn.symm Yd Ye XYn.symm Ud Ue XUn.symm
  have r3 : v {X, V, U} ≤ β := by
    rw [k3, v_compl H]
    have := (st_iff H (card3 de Yd.symm Ye.symm)).1 Lb.eY
    linarith
  have r0 : v {V, Y, U} ≤ β := by
    rw [k0, v_compl H]
    have := (st_iff H (card3 de Xd.symm Xe.symm)).1 Lb.eX
    linarith
  have dXY : 1 - β ≤ v {d, X, Y} := (st_iff H (card3 Xd.symm Yd.symm XYn)).1 Lb.XY
  have dUV : 1 - β ≤ v {d, V, U} := by
    have := (st_iff H (card3 Ud.symm Vd.symm VUn.symm)).1 Lb.UV
    rwa [show ({d, V, U} : Finset (Fin 6)) = {d, U, V} by rw [pair_comm]]
  have dev : v {d, e, V} ≤ β := weak H (card3 de Vd.symm Ve.symm) Lb.eV
  have deu : v {d, e, U} ≤ β := weak H (card3 de Ud.symm Ue.symm) Lb.eU
  have nn2 : ∀ a b : Fin 6, 0 ≤ v {a, b} := fun a b => nn H ⟨a, by simp⟩
  have xv := H.pairs X V XVn
  have xy := H.pairs X Y XYn
  have xu := H.pairs X U XUn
  have vy := H.pairs V Y VYn
  have vu := H.pairs V U VUn
  have yu := H.pairs Y U YUn
  have nxv := nn2 X V
  have nxy := nn2 X Y
  have nxu := nn2 X U
  have nvy := nn2 V Y
  have nvu := nn2 V U
  have nyu := nn2 Y U
  set c := v {d, e, U} with hc
  have c0 : 0 ≤ c := nn H ⟨d, by simp⟩
  have pde : v {d, e} ≤ c := by
    have h := H.sa {d, e} {U} (by simp [Ud, Ue])
    rw [H.zero, add_zero] at h
    have s : ({d, e} : Finset (Fin 6)) ∪ {U} = {d, e, U} := by
      ext t; simp [or_assoc]
    rwa [s] at h
  set γ := max (1 / 12 : ℝ) β with hγ
  have g1 : (1 : ℝ) / 12 ≤ γ := le_max_left _ _
  have g2 : β ≤ γ := le_max_right _ _
  have g3 : γ < 1 / 6 := max_lt (by norm_num) b
  set p := redZ v c d e X V Y U with hp
  have h1e : p.h1 = v {d, e, V} - c := rfl
  have h2e : p.h2 = 0 := by
    show v {d, e, U} - c = 0
    rw [hc]; ring
  have qe : p.q = 1 - c := rfl
  have h1v : v {V, U} < p.h1 := by rw [h1e]; exact hlt
  have h1n : 0 ≤ p.h1 := le_of_lt (lt_of_le_of_lt nvu h1v)
  have h1b : p.h1 ≤ β - c := by rw [h1e]; linarith
  have G : VNM.WallsU.G0 p γ γ := by
    have e1 : p.h1 = v {d, e, V} - c := h1e
    rw [hp]
    constructor <;> try dsimp only [redZ]
    case h10 => rw [← e1]; exact h1n
    case h20 => rw [hc]; simp
    case wd0 => linarith
    case gwD => exact le_rfl
    case gwq => linarith
    case g1 => rw [show v {d, e, U} - c = 0 by rw [hc]; ring, add_zero]; exact hlt.le
    case g3a => linarith
    case g3b => linarith
    case g3c => linarith
    case g3d => linarith
    case g3e => linarith
    case g3f => linarith
    case g3g => linarith
    case g3h => linarith
    case g4a => rw [abs_le]; constructor <;> linarith
    case g4b => rw [abs_le]; constructor <;> linarith
    case g4c => rw [abs_le]; constructor <;> linarith
    case g5a => linarith
    case g5b => linarith
    case g5c => linarith
    case g5d => linarith
    case g6a => linarith
    case g6b => linarith
    case g6c => linarith
    case g6d => linarith
    case g6e => linarith
    case g6f => linarith
    case g6g => linarith
    case g6h => linarith
  set φ := VNM.Walls3.phi γ γ (al p) (be p) with hφ
  have Fp : VNM.WallsU.Phi p γ γ φ (al p) (be p) := by
    have h := VNM.Walls3.phi_ok p γ γ (al p) (be p) G.wd0 G.gwD
    exact ⟨h.lip, h.faceY, h.faceX⟩
  have F : Ph γ γ φ (al p) (be p) := ph_phi p G.wd0 G.gwD
  have compl : ∀ A B : Finset (Fin 6), Aᶜ = B → v B = 1 - v A := fun A B h => by
    rw [← h, v_compl H]
  have cXYU : v {X, Y, U} = 1 - v {d, e, V} := by
    rw [comp X Y U d e V XYn XUn YUn de Vd.symm Ve.symm Xd Xe XVn Yd Ye VYn.symm Ud Ue VUn.symm,
      v_compl H]
  have cXVY : v {X, V, Y} = 1 - v {d, e, U} := by
    rw [comp X V Y d e U XVn XYn VYn de Ud.symm Ue.symm Xd Xe XUn Vd Ve VUn Yd Ye YUn,
      v_compl H]
  set w := redwZ v c X V Y U with hw
  have im : ∀ P : Finset (Fin 4), P ≠ univ → w P = v (P.image (lab4 X V Y U)) :=
    fun P h => if_neg h
  have l0 : lab4 X V Y U 0 = X := rfl
  have l1 : lab4 X V Y U 1 = V := rfl
  have l2 : lab4 X V Y U 2 = Y := rfl
  have l3 : lab4 X V Y U 3 = U := rfl
  have W : Game p w := by
    constructor
    case single =>
      intro i
      have ne : ({i} : Finset (Fin 4)) ≠ univ := fun h => by
        have k := congrArg Finset.card h
        rw [card_singleton] at k
        exact absurd k (by decide)
      rw [im _ ne, image_singleton, H.zero]
    case all => exact if_pos rfl
    case xv => rw [im _ (by decide), image_insert, image_singleton, l0, l1]; rfl
    case xy => rw [im _ (by decide), image_insert, image_singleton, l0, l2]; rfl
    case xu => rw [im _ (by decide), image_insert, image_singleton, l0, l3]; rfl
    case vy => rw [im _ (by decide), image_insert, image_singleton, l1, l2]; rfl
    case vu => rw [im _ (by decide), image_insert, image_singleton, l1, l3]; rfl
    case yu => rw [im _ (by decide), image_insert, image_singleton, l2, l3]; rfl
    case tu =>
      rw [im _ (by decide), image_insert, image_insert, image_singleton, l0, l1, l2, cXVY]
      show _ = 1 - c - (v {d, e, U} - c)
      ring
    case tv =>
      rw [im _ (by decide), image_insert, image_insert, image_singleton, l0, l2, l3, cXYU]
      show _ = 1 - c - (v {d, e, V} - c)
      ring
    case tx => rw [im _ (by decide), image_insert, image_insert, image_singleton, l1, l2, l3]; rfl
    case ty => rw [im _ (by decide), image_insert, image_insert, image_singleton, l0, l1, l3]; rfl
  have st := VNM.WallsU.stableU W G Fp (VNM.WallsU.oi p)
  have img : (univ : Finset (Fin 4)).image (lab4 X V Y U) = ({d, e} : Finset (Fin 6))ᶜ := L.image
  have eff : 1 - c ≤ v (univ.image (lab4 X V Y U)) := by
    rw [img, v_compl H]; linarith
  refine ⟨_, stableV L H.zero c0 (w := w) im (if_pos rfl) H.one st eff
    (fun z z0 sum zd low => ?_)⟩
  -- the underpaid step (Appendix AA, section 4)
  rw [Fin.sum_univ_four] at sum low
  have ze0 := z0 e
  have zd0 := z0 d
  set y0 : Fin 4 → ℝ := fun j => z (lab4 X V Y U j) with hy0
  have n : ∀ j, 0 ≤ y0 j := fun j => z0 _
  change z d + z e + (y0 0 + y0 1 + y0 2 + y0 3) = 1 at sum
  change 1 - c ≤ y0 0 + y0 1 + y0 2 + y0 3 at low
  have goal : ∃ y ∈ VNM.WallsU.V p φ (al p) (be p), ∃ P : Finset (Fin 4), P.Nonempty ∧
      (∀ j ∈ P, y0 j < y j) ∧ (P = {0, 2} ∧ y 0 + y 2 + c ≤ v {d, X, Y} ∨
        P = {1, 3} ∧ y 1 + y 3 + c ≤ v {d, V, U}) := by
    have n00 := n 0
    have n01 := n 1
    have n02 := n 2
    have n03 := n 3
    set μ := max (max β (2 * (1 / 12))) (2 * p.h1) with hμ
    have m1 : β ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
    have m2 : 2 * (1 / 12 : ℝ) ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
    have m3 : 2 * p.h1 ≤ μ := le_max_right _ _
    have μc : μ = β ∨ μ = 2 * (1 / 12) ∨ μ = 2 * p.h1 := by
      rcases max_choice (max β (2 * (1 / 12 : ℝ))) (2 * p.h1) with h | h
      · rcases max_choice β (2 * (1 / 12 : ℝ)) with g | g
        · exact Or.inl (h.trans g)
        · exact Or.inr (Or.inl (h.trans g))
      · exact Or.inr (Or.inr h)
    have cβ : c ≤ β := deu
    have Z1 : c + μ < 1 / 3 := by rcases μc with h | h | h <;> linarith
    have Z2 : 3 * c + 2 * μ + 2 * (1 / 12) < 1 := by rcases μc with h | h | h <;> linarith
    have Z3 : c + μ + p.h1 < 1 / 2 := by rcases μc with h | h | h <;> linarith
    have axy : p.axy ≤ 1 / 12 := xy
    have bl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        max (max (p.axu - x) (p.ayu - y)) p.h2 ≤ 1 / 12 ∧
        max (max (p.axv - x) (p.avy - y)) p.h1 ≤ max (1 / 12) p.h1 :=
      fun x y x0 y0' =>
        ⟨max_le (max_le (show v {X, U} - x ≤ 1 / 12 by linarith)
          (show v {Y, U} - y ≤ 1 / 12 by linarith)) (by rw [h2e]; norm_num),
          max_le (max_le (le_trans (show v {X, V} - x ≤ 1 / 12 by linarith) (le_max_left _ _))
            (le_trans (show v {V, Y} - y ≤ 1 / 12 by linarith) (le_max_left _ _)))
            (le_max_right _ _)⟩
    have mh : 1 / 12 + max (1 / 12) p.h1 ≤ μ := by
      rcases max_choice (1 / 12 : ℝ) p.h1 with h | h <;> rw [h] <;> linarith
    have two : ∀ (y : Fin 4 → ℝ) (i j : Fin 4), y0 i < y i → y0 j < y j →
        ∀ k ∈ ({i, j} : Finset (Fin 4)), y0 k < y k := fun y i j a b k hk => by
      rcases mem_insert.1 hk with h | h
      · rw [h]; exact a
      · rw [mem_singleton.1 h]; exact b
    by_cases c1 : y0 0 + y0 2 < p.q - μ
    · have aq : p.axy < p.q - μ := by rw [qe]; linarith
      set S := (max p.axy (y0 0 + y0 2) + (p.q - μ)) / 2 with hS
      have m : max p.axy (y0 0 + y0 2) < p.q - μ := max_lt aq c1
      have k1 := le_max_left p.axy (y0 0 + y0 2)
      have k2 := le_max_right p.axy (y0 0 + y0 2)
      set t := (S - y0 0 - y0 2) / 2 with ht
      have t0 : 0 < t := by rw [ht, hS]; linarith
      have s2 : y0 0 + t + (y0 2 + t) = S := by rw [ht]; ring
      obtain ⟨a, b'⟩ := bl (y0 0 + t) (y0 2 + t) (by linarith) (by linarith)
      obtain ⟨u, _, _, _, mem⟩ := VNM.WallsU.surfAt (φ := φ) (α := al p) (β := be p) G
        (y0 0 + t) (y0 2 + t) _ _ (by linarith) (by linarith)
        (by rw [s2, hS]; linarith) rfl rfl (by rw [hS] at s2; linarith)
      refine ⟨_, mem, {0, 2}, insert_nonempty _ _, two _ 0 2 (show y0 0 < y0 0 + t by linarith)
        (show y0 2 < y0 2 + t by linarith), Or.inl ⟨rfl, ?_⟩⟩
      show y0 0 + t + (y0 2 + t) + c ≤ v {d, X, Y}
      rw [s2, hS]
      linarith
    rw [not_lt] at c1
    have z13 : y0 1 + y0 3 ≤ c + μ := by linarith
    obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min ((1 - 3 * c - 2 * μ - 2 * (1 / 12)) / 4)
        (1 / 16) := exists_between (lt_min (by linarith) (by norm_num))
    have t1 := lt_of_lt_of_le tb (min_le_left _ _)
    have t2 := lt_of_lt_of_le tb (min_le_right _ _)
    set u0 := max (y0 3) p.h2 with hu0
    set v0 := max (y0 1) p.h1 with hv0
    have u03 : u0 = y0 3 := by rw [hu0, h2e]; exact max_eq_left n03
    have d1 : y0 1 ≤ v0 := le_max_left _ _
    have d2 : p.h1 ≤ v0 := le_max_right _ _
    have uu : u0 ≤ c + μ := by rw [u03]; linarith
    have vv : v0 ≤ c + μ := max_le (by linarith) (by linarith)
    have uv0 : u0 + v0 ≤ c + μ + p.h1 := by
      rw [u03]
      rcases max_cases (y0 1) p.h1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rw [hv0, e1] <;> linarith
    set u := max u0 (v0 - γ) + t with hu
    set vv' := max v0 (u0 - γ) + t with hv
    have c3 : u0 + t ≤ u := by rw [hu]; linarith [le_max_left u0 (v0 - γ)]
    have c4 : v0 + t ≤ vv' := by rw [hv]; linarith [le_max_left v0 (u0 - γ)]
    have γ0 : 0 ≤ γ := by linarith
    have c5 : u ≤ c + μ + t := by
      have : max u0 (v0 - γ) ≤ c + μ := max_le uu (by linarith)
      rw [hu]; linarith
    have c6 : vv' ≤ c + μ + t := by
      have : max v0 (u0 - γ) ≤ c + μ := max_le vv (by linarith)
      rw [hv]; linarith
    have s13 : u + vv' ≤ 1 / 2 + 2 * t := by
      have k1 : u0 + v0 ≤ 1 / 2 := by linarith
      have cγ : c ≤ γ := cβ.trans g2
      have k2 : 2 * u0 - γ ≤ 1 / 2 := by rcases μc with h | h | h <;> linarith
      have k3 : 2 * v0 - γ ≤ 1 / 2 := by rcases μc with h | h | h <;> linarith
      rcases max_cases u0 (v0 - γ) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases max_cases v0 (u0 - γ) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rw [hu, hv, e3, e1] <;> linarith
    have e1 : u - vv' ≤ γ := by
      have : max u0 (v0 - γ) ≤ max v0 (u0 - γ) + γ :=
        max_le (by linarith [le_max_right v0 (u0 - γ)]) (by linarith [le_max_left v0 (u0 - γ)])
      rw [hu, hv]; linarith
    have e2 : -γ ≤ u - vv' := by
      have : max v0 (u0 - γ) ≤ max u0 (v0 - γ) + γ :=
        max_le (by linarith [le_max_right u0 (v0 - γ)]) (by linarith [le_max_left u0 (v0 - γ)])
      rw [hu, hv]; linarith
    set x := p.q / 2 - vv' with hx
    set y := p.q / 2 - u with hy
    have xα : (1 : ℝ) / 12 ≤ x := by rw [hx, qe]; linarith
    have yα : (1 : ℝ) / 12 ≤ y := by rw [hy, qe]; linarith
    have l : max (max (p.axu - x) (p.ayu - y)) p.h2 = p.h2 :=
      max_eq_right (max_le (show v {X, U} - x ≤ p.h2 by rw [h2e]; linarith)
        (show v {Y, U} - y ≤ p.h2 by rw [h2e]; linarith))
    have m : max (max (p.axv - x) (p.avy - y)) p.h1 = p.h1 :=
      max_eq_right (max_le (show v {X, V} - x ≤ p.h1 by linarith)
        (show v {V, Y} - y ≤ p.h1 by linarith))
    have R : p.q - x - y = u + vv' := by rw [hx, hy]; ring
    have D : x - y = u - vv' := by rw [hx, hy]; ring
    have xy' : p.axy ≤ x + y := by linarith
    have room : p.h2 + p.h1 ≤ p.q - x - y := by
      have : 0 ≤ u0 := by rw [u03]; exact n03
      rw [R, h2e]; linarith
    obtain ⟨ee, he, _, _, mem⟩ := VNM.WallsU.surfAt (φ := φ) (α := al p) (β := be p) G x y _ _
      (by linarith) (by linarith) xy' l.symm m.symm room
    have eu : ee = u := by
      have ph : φ (u - vv') = u - vv' := by
        rw [F.mid _ (by linarith) (by linarith), VNM.Walls3.clip, min_eq_left e1, max_eq_right e2]
      have half : (u + vv' + (u - vv')) / 2 = u := by ring
      have u00 : 0 ≤ u0 := by rw [u03]; exact n03
      have lo : p.h2 ≤ u := by rw [h2e]; linarith
      have hi : u ≤ u + vv' - p.h1 := by linarith
      rw [he, R, D, ph, half, min_eq_left hi, max_eq_right lo]
    have ev : p.q - x - y - ee = vv' := by rw [eu, R]; ring
    rw [ev, eu] at mem
    have u00 : 0 ≤ u0 := by rw [u03]; exact n03
    refine ⟨_, mem, {1, 3}, insert_nonempty _ _, two _ 1 3 (show y0 1 < vv' by linarith)
      (show y0 3 < u by linarith), Or.inr ⟨rfl, ?_⟩⟩
    show vv' + u + c ≤ v {d, V, U}
    linarith
  obtain ⟨y, hy, P, ne, lt, h⟩ := goal
  refine ⟨y, hy, P, ne, lt, ?_⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [sum_pair (by decide), image_insert, image_singleton, l0, l2]; exact h
  · rw [sum_pair (by decide), image_insert, image_singleton, l1, l3]; exact h

/-- **The small-pairs theorem, every pattern except type 13.** -/
theorem small_pairs (H : Small v β) (nD : ¬ Design v) : Solvable v :=
  solvable_of_IIIb H nD (caseIIIb H)

#print axioms VNM.SmallPairs.small_pairs

end VNM.SmallPairs
