import Theorem13L

/-!
RULE.md §26.1 (EXISTENCE v54): types 8, 11, 12.  `{d,e}X`, `{d,e}Y` strong, `{d,e}u`, `{d,e}v`
weak, `{d,X,Y}`, `{d,u,v}` strong.  `K = {x_d = c, x_e = 0} × W**` is stable under condition B.
The four-player part is `Walls2.stableW2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.Types81112

open VNM.Shape VNM.Walls VNM.Walls2 VNM.Type13L VNM.LargeNear

variable {v : Finset (Fin 6) → ℝ} {a b ε : ℝ}

/-- The labelling: `0,1,2,3` of the reduced game are `X, V, Y, U`. -/
structure Lab (v : Finset (Fin 6) → ℝ) (d e X V Y U : Fin 6) : Prop where
  ne : d ≠ e ∧ X ≠ V ∧ X ≠ Y ∧ X ≠ U ∧ V ≠ Y ∧ V ≠ U ∧ Y ≠ U
  out : X ≠ d ∧ X ≠ e ∧ V ≠ d ∧ V ≠ e ∧ Y ≠ d ∧ Y ≠ e ∧ U ≠ d ∧ U ≠ e
  eX : St v {d, e, X}
  eY : St v {d, e, Y}
  eU : ¬ St v {d, e, U}
  eV : ¬ St v {d, e, V}
  XY : St v {d, X, Y}
  UV : St v {d, U, V}

lemma phi_mid {wd D : ℝ} (w : wd ≤ 1 / 4) (α β : Bool) (l : -wd ≤ D) (u : D ≤ wd) :
    phi (1 / 4) wd α β D = D := by
  have w0 : 0 ≤ wd := by linarith
  have c : clip wd D = D := by rw [clip, min_eq_left u, max_eq_right l]
  have c1 : clip wd (-D - 1 / 4 - wd) = -wd := by
    rw [clip, min_eq_left (by linarith), max_eq_left (by linarith)]
  have c2 : clip wd (1 / 4 + wd - D) = wd := by
    rw [clip, min_eq_right (by linarith), max_eq_right (by linarith)]
  have e1 : (if α then clip wd (-D - 1 / 4 - wd) else -wd) = -wd := by
    cases α
    exacts [rfl, c1]
  have e2 : (if β then wd else clip wd (1 / 4 + wd - D)) = wd := by
    cases β
    exacts [c2, rfl]
  unfold phi
  rw [e1, e2, c, max_eq_left l, min_eq_left u]

/-- The set of the theorem. -/
def K (v : Finset (Fin 6) → ℝ) (d e X V Y U : Fin 6) (wd : ℝ) : Set (Fin 6 → ℝ) :=
  VNM.Type13L.K v d e X V Y U wd

/-- **§26.1.** -/
theorem stable {d e X V Y U : Fin 6} (N : Game13B v a b ε) (b5 : b ≤ 1 / 5)
    (Lb : Lab v d e X V Y U) (hB : WorthB (red4 v d e X V Y U)) {wd : ℝ}
    (cw : v {d, e} ≤ wd) (w1 : wd ≤ 27 * a / 25) :
    IsStable v (K v d e X V Y U wd) := by
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, eX, eY, eU, eV, sXY,
    sUV⟩ := Lb
  have S := N.toSetting
  have a0 := S.a0
  have ε0 := S.ε0
  have a15 := N.a15
  have ε25 := N.ε25
  obtain ⟨cX, cV, cY, cU⟩ := compl4 S (d := d) (e := e) (X := X) (V := V) (Y := Y) (U := U)
    ⟨de, XV, XY, XU, VY, VU, YU⟩ ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩
  set f := lab4 X V Y U with hf
  set c := v {d, e} with hc
  set p := red4 v d e X V Y U with hp
  set w : Finset (Fin 4) → ℝ := fun T => v (T.image f) with hw
  have pc := S.pair d e de
  rw [← hc] at pc
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (simp only [hf, lab4] at h
           exact absurd h (by simp [XV, XY, XU, VY, VU, YU, XV.symm, XY.symm, XU.symm, VY.symm,
             VU.symm, YU.symm]))
  have fd : ∀ i, f i ≠ d := fun i => by
    fin_cases i
    exacts [Xd, Vd, Yd, Ud]
  have fe : ∀ i, f i ≠ e := fun i => by
    fin_cases i
    exacts [Xe, Ve, Ye, Ue]
  have im1 : ∀ i : Fin 4, ({i} : Finset (Fin 4)).image f = {f i} := fun i => image_singleton _ _
  have im2 : ∀ i j : Fin 4, ({i, j} : Finset (Fin 4)).image f = {f i, f j} := fun i j => by
    rw [image_insert, image_singleton]
  have im3 : ∀ i j k : Fin 4, ({i, j, k} : Finset (Fin 4)).image f = {f i, f j, f k} :=
    fun i j k => by rw [image_insert, im2]
  have imu : (univ : Finset (Fin 4)).image f = {d, e}ᶜ := by
    refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hi
      rw [mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨fd j, fe j⟩
    · rw [card_image_of_injective _ inj, card_compl, card_pair de]
      rfl
  have comp : v {d, e}ᶜ = 1 - c := by
    have := S.cs {d, e}
    rw [S.one, ← hc] at this
    linarith
  have vT : v ((univ : Finset (Fin 4)).image f) = 1 - c := by rw [imu, comp]
  have W : Game p w := by
    constructor
    case single => intro i; show v (({i} : Finset (Fin 4)).image f) = 0; rw [im1]; exact S.zero _
    case all => exact vT
    case xv => show v (({0, 1} : Finset (Fin 4)).image f) = v {X, V}; rw [im2]; rfl
    case xy => show v (({0, 2} : Finset (Fin 4)).image f) = v {X, Y}; rw [im2]; rfl
    case xu => show v (({0, 3} : Finset (Fin 4)).image f) = v {X, U}; rw [im2]; rfl
    case vy => show v (({1, 2} : Finset (Fin 4)).image f) = v {V, Y}; rw [im2]; rfl
    case vu => show v (({1, 3} : Finset (Fin 4)).image f) = v {V, U}; rw [im2]; rfl
    case yu => show v (({2, 3} : Finset (Fin 4)).image f) = v {Y, U}; rw [im2]; rfl
    case tu =>
      show v (({0, 1, 2} : Finset (Fin 4)).image f) = 1 - c - (1 - c - v {X, V, Y})
      rw [im3, sub_sub_cancel]; rfl
    case tv =>
      show v (({0, 2, 3} : Finset (Fin 4)).image f) = 1 - c - (1 - c - v {X, Y, U})
      rw [im3, sub_sub_cancel]; rfl
    case tx => show v (({1, 2, 3} : Finset (Fin 4)).image f) = v {V, Y, U}; rw [im3]; rfl
    case ty => show v (({0, 1, 3} : Finset (Fin 4)).image f) = v {X, V, U}; rw [im3]; rfl
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have sX := S.strong _ (k3 X Xd Xe) eX
  have sY := S.strong _ (k3 Y Yd Ye) eY
  have wU := S.weak _ (k3 U Ud Ue) eU
  have wV := S.weak _ (k3 V Vd Ve) eV
  have dXY := (S.strong _ (VNM.Type13.card3 Xd.symm Yd.symm XY) sXY).1
  have dUV := (S.strong _ (VNM.Type13.card3 Ud.symm Vd.symm VU.symm) sUV).1
  have near : ∀ i j : Fin 6, i ≠ j → |v {i, j} - a| ≤ ε := fun i j ij => by
    have := S.pair i j ij
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have Nm : NearB p a b c ε wd := by
    refine
      { a0 := a0, a1 := a15, e0 := ε0, e1 := ε25, wB := hB, b1 := N.b1, q := rfl,
        cc := near d e de, xv := near X V XV, xy := near X Y XY, xu := near X U XU,
        vy := near V Y VY, vu := near V U VU, yu := near Y U YU,
        h1 := ?_, h2 := ?_, r0 := ?_, r3 := ?_, w0 := cw, w1 := w1 }
    · show |1 - c - v {X, Y, U} - (b - c)| ≤ ε
      rw [cV, abs_le]; constructor <;> linarith [wV.1, wV.2]
    · show |1 - c - v {X, V, Y} - (b - c)| ≤ ε
      rw [cU, abs_le]; constructor <;> linarith [wU.1, wU.2]
    · show |v {V, Y, U} - b| ≤ ε
      rw [cX, abs_le]; constructor <;> linarith [sX.1, sX.2]
    · show |v {X, V, U} - b| ≤ ε
      rw [cY, abs_le]; constructor <;> linarith [sY.1, sY.2]
  have G : Walls2.G p (1 / 4) wd := near_GB Nm
  have W2s := stableW2 W G
  have pq : p.q = 1 - c := rfl
  have wd0 := G.wd0
  have wD := G.gwD
  -- sums over the six players
  have split : ∀ g : Fin 6 → ℝ, ∑ i, g i = g d + g e + ∑ j, g (f j) := fun g => by
    have h1 := sum_add_sum_compl ({d, e} : Finset (Fin 6)) g
    rw [← imu, sum_image inj.injOn, sum_pair de] at h1
    linarith
  have four : ∀ g : Fin 4 → ℝ, ∑ j, g j = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have imp : ∀ x : Fin 6 → ℝ, x ∈ imputations v ↔ (∑ i, x i = 1 ∧ ∀ i, 0 ≤ x i) := fun x => by
    unfold imputations
    simp only [Set.mem_ofPred_eq, S.one, S.zero]
  have imp4 : ∀ t : Fin 4 → ℝ, t ∈ imputations w ↔ Pay p t := fun t => by
    have s1 : ∀ i, w {i} = 0 := W.single
    unfold imputations Pay
    simp only [Set.mem_ofPred_eq, s1, W.all, four]
    exact and_comm
  have inW : ∀ x ∈ K v d e X V Y U wd, x d = c ∧ x e = 0 ∧ Pay p (x ∘ f) := fun x hx =>
    ⟨hx.1, hx.2.1, (imp4 _).1 (W2s.1 hx.2.2)⟩
  have dom4 : ∀ (s t : Fin 4 → ℝ) (x z : Fin 6 → ℝ), x ∘ f = s → z ∘ f = t → Dominates w s t →
      Dominates v x z := by
    rintro s t x z rfl rfl ⟨P, ne, le, lt⟩
    refine ⟨P.image f, ne.image f, ?_, fun i hi => ?_⟩
    · rw [sum_image inj.injOn]; exact le
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    exact lt j hj
  -- the point of `K` with a given payoff on the four players
  have ext6 : ∀ s : Fin 4 → ℝ, s ∈ W2 p (1 / 4) wd →
      ∃ x ∈ K v d e X V Y U wd, x d = c ∧ x ∘ f = s := by
    intro s hs
    set x : Fin 6 → ℝ := fun i => if i = d then c else if i = e then 0 else
      if i = X then s 0 else if i = V then s 1 else if i = Y then s 2 else s 3 with hx
    have xd : x d = c := by simp [hx]
    have xe : x e = 0 := by simp [hx, de.symm]
    have xf : x ∘ f = s := by
      funext j
      fin_cases j
      · show x X = s 0
        simp [hx, Xd, Xe]
      · show x V = s 1
        simp [hx, Vd, Ve, XV.symm]
      · show x Y = s 2
        simp [hx, Yd, Ye, XY.symm, VY.symm]
      · show x U = s 3
        simp [hx, Ud, Ue, XU.symm, VU.symm, YU.symm]
    refine ⟨x, ⟨xd, xe, ?_⟩, xd, xf⟩
    show x ∘ f ∈ W2 p (1 / 4) wd
    rw [xf]; exact hs
  have sumTv : v ((univ : Finset (Fin 4)).image f) = p.q := vT
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨xd, xe, pay⟩ := inW x hx
    rw [imp]
    refine ⟨?_, fun i => ?_⟩
    · have t := pay.2
      simp only [Function.comp_apply] at t
      rw [split, four, xd, xe]
      linarith [pq]
    by_cases id : i = d
    · rw [id, xd]; linarith
    by_cases ie : i = e
    · rw [ie, xe]
    have : i ∈ (univ : Finset (Fin 4)).image f := by
      rw [imu, mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨id, ie⟩
    obtain ⟨j, _, k⟩ := mem_image.1 this
    rw [← k]; exact pay.1 j
  rw [imp] at hz
  constructor
  · -- internal
    rintro zK ⟨x, xK, R, ne, le, lt⟩
    obtain ⟨xd, xe, xpay⟩ := inW x xK
    obtain ⟨zd, ze, zpay⟩ := inW z zK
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
    have d4 : Dominates w (x ∘ f) (z ∘ f) := by
      refine ⟨P, ne.of_image, ?_, fun j hj => lt _ (mem_image_of_mem f hj)⟩
      rw [sum_image inj.injOn] at le
      exact le
    exact ((W2s.2 (z ∘ f) ((imp4 _).2 zpay)).1 zK.2.2) ⟨x ∘ f, xK.2.2, d4⟩
  · -- external
    intro nd
    by_contra out
    apply nd
    have zsum := hz.1
    rw [split, four] at zsum
    have z0 : ∀ j, 0 ≤ z (f j) := fun j => hz.2 _
    have zd0 := hz.2 d
    have ze0 := hz.2 e
    by_cases big : c ≤ z d
    · -- `d` is not underpaid
      set s := p.q - (z (f 0) + z (f 1) + z (f 2) + z (f 3)) with hs
      have s0 : 0 ≤ s := by linarith [pq]
      set t : Fin 4 → ℝ := fun j => z (f j) + s / 4 with ht
      have tpay : Pay p t := by
        refine ⟨fun j => by have := z0 j; simp only [ht]; linarith, ?_⟩
        simp only [ht]; linarith
      by_cases tW : t ∈ W2 p (1 / 4) wd
      · obtain ⟨x, xK, xd, xf⟩ := ext6 t tW
        rcases eq_or_lt_of_le s0 with h | h
        · refine absurd (show z ∈ K v d e X V Y U wd from ⟨?_, ?_, ?_⟩) out
          · show z d = c
            linarith [pq]
          · linarith [pq]
          have : z ∘ lab4 X V Y U = t := by
            funext j
            show z (f j) = z (f j) + s / 4
            linarith
          show z ∘ lab4 X V Y U ∈ W2 p (1 / 4) wd
          rw [this]; exact tW
        refine ⟨x, xK, (univ : Finset (Fin 4)).image f, univ_nonempty.image f, ?_, fun i hi => ?_⟩
        · rw [sum_image inj.injOn, sumTv]
          have e : ∀ j, x (f j) = t j := fun j => congrFun xf j
          simp only [e]
          rw [four]; exact tpay.2.le
        obtain ⟨j, _, rfl⟩ := mem_image.1 hi
        have e : x (f j) = t j := congrFun xf j
        rw [e]; simp only [ht]; linarith
      · have ti : t ∈ imputations w := (imp4 _).2 tpay
        have dm : ∃ y ∈ W2 p (1 / 4) wd, Dominates w y t := by
          by_contra h
          exact tW ((W2s.2 t ti).2 h)
        obtain ⟨y, yW, P, ne, le, lt⟩ := dm
        obtain ⟨x, xK, xd, xf⟩ := ext6 y yW
        refine ⟨x, xK, dom4 y (z ∘ f) x z xf rfl ⟨P, ne, le, fun j hj => ?_⟩⟩
        have := lt j hj
        simp only [ht] at this
        show z (f j) < y j
        linarith
    · -- `d` is underpaid
      rw [not_le] at big
      have c0 : 0 ≤ c := by linarith
      set M := max (max (a + ε) p.h1) (max p.h2 ((b + ε) / 2)) with hM
      have M1 : a + ε ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have M2 : p.h1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have M3 : p.h2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have M4 : (b + ε) / 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have h1b := abs_le.1 Nm.h1
      have h2b := abs_le.1 Nm.h2
      have cc := abs_le.1 Nm.cc
      have xv := abs_le.1 Nm.xv
      have xy := abs_le.1 Nm.xy
      have xu := abs_le.1 Nm.xu
      have vy := abs_le.1 Nm.vy
      have yu := abs_le.1 Nm.yu
      obtain ⟨l1, l2, lb⟩ := Nm.low
      have key : 3 * c + 4 * M + b + ε < 1 := by
        have : M < (1 - 3 * c - b - ε) / 4 := by
          rw [hM]
          simp only [max_lt_iff]
          refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        linarith
      by_cases low : z (f 0) + z (f 2) < p.q - 2 * M
      · -- through `{d, X, Y}`
        set s := (p.q - 2 * M - z (f 0) - z (f 2)) / 2 with hs
        have s0 : 0 < s := by linarith
        have z00 := z0 0
        have z02 := z0 2
        obtain ⟨u, -, -, -, mem⟩ := surfAt
          (φ := phi (1 / 4) wd (alpha p) (beta p)) (α := alpha p) (β := beta p) G
          (z (f 0) + s) (z (f 2) + s)
          (max (max (p.axu - (z (f 0) + s)) (p.ayu - (z (f 2) + s))) p.h2)
          (max (max (p.axv - (z (f 0) + s)) (p.avy - (z (f 2) + s))) p.h1)
          (by linarith) (by linarith) (by linarith [pq]) rfl rfl (by
            have m1 : max (max (p.axu - (z (f 0) + s)) (p.ayu - (z (f 2) + s))) p.h2 ≤ M :=
              max_le (max_le (by linarith) (by linarith)) M3
            have m2 : max (max (p.axv - (z (f 0) + s)) (p.avy - (z (f 2) + s))) p.h1 ≤ M :=
              max_le (max_le (by linarith) (by linarith)) M2
            linarith)
        obtain ⟨x, xK, xd, xf⟩ := ext6 _ mem
        have xX : x X = z (f 0) + s := by
          have := congrFun xf 0
          exact this
        have xY : x Y = z (f 2) + s := by
          have := congrFun xf 2
          exact this
        refine ⟨x, xK, {d, X, Y}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
        · rw [sum_insert (by simp [Xd.symm, Yd.symm]), sum_pair XY, xd, xX, xY]
          linarith [pq]
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with h | h | h
        · rw [h, xd]; exact big
        · rw [h, xX]; show z (f 0) < _; linarith
        · rw [h, xY]; show z (f 2) < _; linarith
      · -- through `{d, u, v}`
        rw [not_lt] at low
        have zv := z0 1
        have zu := z0 3
        have z00 := z0 0
        have z02 := z0 2
        have two : z (f 1) + z (f 3) ≤ c + 2 * M := by linarith [pq]
        set δ := (1 - 3 * c - 4 * M - b - ε) / 4 with hδ
        have δ0 : 0 < δ := by linarith
        set u0 := max (z (f 3)) p.h2 with hu0
        set v0 := max (z (f 1)) p.h1 with hv0
        set u := max u0 (v0 - wd) + δ with hu
        set t := max v0 (u0 - wd) + δ with ht
        have u1 : z (f 3) ≤ u0 := le_max_left _ _
        have u2 : p.h2 ≤ u0 := le_max_right _ _
        have v1 : z (f 1) ≤ v0 := le_max_left _ _
        have v2 : p.h1 ≤ v0 := le_max_right _ _
        have ub : u0 ≤ c + 2 * M := max_le (by linarith) (by linarith)
        have vb : v0 ≤ c + 2 * M := max_le (by linarith) (by linarith)
        have u3 : u0 ≤ max u0 (v0 - wd) := le_max_left _ _
        have v3 : v0 ≤ max v0 (u0 - wd) := le_max_left _ _
        have um : max u0 (v0 - wd) ≤ c + 2 * M := max_le ub (by linarith)
        have vm : max v0 (u0 - wd) ≤ c + 2 * M := max_le vb (by linarith)
        have d1 : u - t ≤ wd := by
          have : max u0 (v0 - wd) ≤ max v0 (u0 - wd) + wd :=
            max_le (by linarith [le_max_right v0 (u0 - wd)]) (by linarith)
          linarith
        have d2 : -wd ≤ u - t := by
          have : max v0 (u0 - wd) ≤ max u0 (v0 - wd) + wd :=
            max_le (by linarith [le_max_right u0 (v0 - wd)]) (by linarith)
          linarith
        have wq := G.gwq
        have Xge : p.axu - p.h2 ≤ p.q / 2 - t ∧ p.axv - p.h1 ≤ p.q / 2 - t ∧ 0 ≤ p.q / 2 - t := by
          have : M < p.q / 4 + (p.h2 - p.axu) / 2 - c / 2 - δ / 2 ∧
              M < p.q / 4 + (p.h1 - p.axv) / 2 - c / 2 - δ / 2 ∧
              M < p.q / 4 - c / 2 - δ / 2 := by
            rw [hM]
            simp only [max_lt_iff]
            refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
              linarith [pq]
          refine ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2]⟩
        have Yge : p.ayu - p.h2 ≤ p.q / 2 - u ∧ p.avy - p.h1 ≤ p.q / 2 - u ∧ 0 ≤ p.q / 2 - u := by
          have : M < p.q / 4 + (p.h2 - p.ayu) / 2 - c / 2 - δ / 2 ∧
              M < p.q / 4 + (p.h1 - p.avy) / 2 - c / 2 - δ / 2 ∧
              M < p.q / 4 - c / 2 - δ / 2 := by
            rw [hM]
            simp only [max_lt_iff]
            refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
              linarith [pq]
          refine ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2]⟩
        have lu' : lu p ![p.q / 2 - t, t, p.q / 2 - u, u] ≤ u := by
          unfold lu
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          exact max_le (max_le (by linarith [Xge.1]) (by linarith [Yge.1])) (by linarith)
        have lv' : lv p ![p.q / 2 - t, t, p.q / 2 - u, u] ≤ t := by
          unfold lv
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          exact max_le (max_le (by linarith [Xge.2.1]) (by linarith [Yge.2.1])) (by linarith)
        have mem : ![p.q / 2 - t, t, p.q / 2 - u, u] ∈ W2 p (1 / 4) wd := by
          refine ⟨⟨fun j => ?_, ?_⟩, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
          · fin_cases j
            · exact Xge.2.2
            · show 0 ≤ t
              linarith
            · exact Yge.2.2
            · show 0 ≤ u
              linarith
          · show p.q / 2 - t + t + (p.q / 2 - u) + u = p.q
            ring
          · show p.axy ≤ p.q / 2 - t + (p.q / 2 - u)
            linarith [pq]
          · show _ ≤ p.q - (p.q / 2 - t) - (p.q / 2 - u)
            linarith
          · have R : p.q - (p.q / 2 - t) - (p.q / 2 - u) = u + t := by ring
            have D : p.q / 2 - t - (p.q / 2 - u) = u - t := by ring
            show u = max _ (min ((p.q - (p.q / 2 - t) - (p.q / 2 - u) +
              phi (1 / 4) wd (alpha p) (beta p) (p.q / 2 - t - (p.q / 2 - u))) / 2)
              (p.q - (p.q / 2 - t) - (p.q / 2 - u) - _))
            rw [R, D, phi_mid wD _ _ d2 d1]
            have h : (u + t + (u - t)) / 2 = u := by ring
            rw [h, min_eq_left (by linarith), max_eq_right lu']
        obtain ⟨x, xK, xd, xf⟩ := ext6 _ mem
        have xV : x V = t := by
          have := congrFun xf 1
          exact this
        have xU : x U = u := by
          have := congrFun xf 3
          exact this
        refine ⟨x, xK, {d, U, V}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
        · rw [sum_insert (by simp [Ud.symm, Vd.symm]), sum_pair VU.symm, xd, xU, xV]
          linarith
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with h | h | h
        · rw [h, xd]; exact big
        · rw [h, xU]; show z (f 3) < _; linarith
        · rw [h, xV]; show z (f 1) < _; linarith

/-! ## A member -/

def blocks : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 4, 5}, {0, 2, 4},
   {2, 3, 5}, {2, 3, 4}, {1, 3, 4}, {1, 2, 5}, {1, 2, 4}}

def tw (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1
  else if S.card = 3 then (if S ∈ blocks then 18 else 2)
  else if S.card = 4 then 19
  else 20

/-- `a = 1/20`, `b = 1/10`: pairs `1/20`, triples `1/10` or `9/10`. -/
noncomputable def member : Finset (Fin 6) → ℝ := fun S => (tw S : ℝ) / 20

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw_compl : ∀ S : Finset (Fin 6), tw S + tw Sᶜ = tw univ := by decide

lemma val (S : Finset (Fin 6)) (n : ℕ) (h : tw S = n) : member S = n / 20 := by
  unfold member; rw [h]

lemma member_pair (S : Finset (Fin 6)) (k : S.card = 2) : member S = 1 / 20 := by
  rw [val S 1 (by unfold tw; rw [k]; rfl)]; norm_num

lemma member_triple (S : Finset (Fin 6)) (k : S.card = 3) :
    member S = if S ∈ blocks then 18 / 20 else 2 / 20 := by
  split_ifs with z
  · rw [val S 18 (by unfold tw; rw [k, if_pos z]; rfl)]; norm_num
  · rw [val S 2 (by unfold tw; rw [k, if_neg z]; rfl)]; norm_num

lemma member_game : Game13B member (1 / 20) (1 / 10) 0 := by
  refine ⟨⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · rw [val _ 0 (by unfold tw; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U dis) (by norm_num)
  · unfold member
    rw [← add_div]
    congr 1
    exact_mod_cast tw_compl S
  · rw [val univ 20 (by decide)]; norm_num
  · rw [member_pair S k]; norm_num
  · rw [member_triple S k]
    split_ifs
    · right; norm_num
    · left; norm_num

lemma member_St (S : Finset (Fin 6)) (k : S.card = 3) : St member S ↔ S ∈ blocks := by
  unfold St
  rw [member_triple S k]
  split_ifs with c
  · exact iff_of_true (Or.inl (by norm_num)) c
  · refine iff_of_false (fun h => ?_) c
    rcases h with h | h
    · norm_num at h
    · norm_num at h

/-- `d = 0`, `e = 1`, `(X, V, Y, U) = (2, 4, 3, 5)`. -/
lemma member_lab : Lab member 0 1 2 4 3 5 where
  ne := by decide
  out := by decide
  eX := (member_St _ (by decide)).2 (by decide)
  eY := (member_St _ (by decide)).2 (by decide)
  eU := fun h => absurd ((member_St _ (by decide)).1 h) (by decide)
  eV := fun h => absurd ((member_St _ (by decide)).1 h) (by decide)
  XY := (member_St _ (by decide)).2 (by decide)
  UV := (member_St _ (by decide)).2 (by decide)

lemma member_B : WorthB (red4 member 0 1 2 4 3 5) := by
  obtain ⟨cX, cV, cY, cU⟩ := compl4 member_game.toSetting (d := 0) (e := 1) (X := 2) (V := 4)
    (Y := 3) (U := 5) member_lab.ne member_lab.out
  have p : ∀ i j : Fin 6, i ≠ j → member {i, j} = 1 / 20 := fun i j h =>
    member_pair _ (card_pair h)
  have t : ∀ r : Fin 6, r ≠ 0 → r ≠ 1 → member {0, 1, r} =
      if ({0, 1, r} : Finset (Fin 6)) ∈ blocks then 18 / 20 else 2 / 20 := fun r h h' =>
    member_triple _ (VNM.Type13.card3 (by decide) h.symm h'.symm)
  unfold WorthB E1 E2 E3 E4 red4
  dsimp only
  rw [cX, cY, cV, cU, t 2 (by decide) (by decide), t 3 (by decide) (by decide),
    t 4 (by decide) (by decide), t 5 (by decide) (by decide),
    if_pos (show ({0, 1, 2} : Finset (Fin 6)) ∈ blocks by decide),
    if_pos (show ({0, 1, 3} : Finset (Fin 6)) ∈ blocks by decide),
    if_neg (show ({0, 1, 4} : Finset (Fin 6)) ∉ blocks by decide),
    if_neg (show ({0, 1, 5} : Finset (Fin 6)) ∉ blocks by decide),
    p 0 1 (by decide), p 4 3 (by decide), p 3 5 (by decide), p 2 4 (by decide),
    p 2 5 (by decide), p 4 5 (by decide)]
  norm_num

theorem member_solvable : Solvable member :=
  ⟨_, stable member_game (by norm_num) member_lab member_B (wd := 1 / 20)
    (le_of_eq (member_pair _ (by decide))) (by norm_num)⟩

end VNM.Types81112

#print axioms VNM.Types81112.stable
#print axioms VNM.Types81112.member_solvable
