import KSix
import Theorem13L

/-!
Theorem K for near-equal games, and the whole near-equal statement of EXISTENCE v59.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.ThmK

open VNM.Shape VNM.Walls VNM.Walls3 VNM.LargeNear VNM.Type13 VNM.ZeroD VNM.Strip VNM.Assembly VNM.NearEqualAll

variable {v : Finset (Fin 6) → ℝ} {a b ε c : ℝ} {d e X V Y U : Fin 6}

/-- The total `c = (v(dev) + v(deu) - v(vu)) / 2`. -/
noncomputable def cK (v : Finset (Fin 6) → ℝ) (d e V U : Fin 6) : ℝ :=
  (v {d, e, V} + v {d, e, U} - v {V, U}) / 2

/-- The reduced game on `T = (X, V, Y, U)` at total `1 - c`. -/
def red (v : Finset (Fin 6) → ℝ) (c : ℝ) (d e X V Y U : Fin 6) : P :=
  ⟨1 - c, v {X, V}, v {X, Y}, v {X, U}, v {V, Y}, v {V, U}, v {Y, U},
    v {d, e, V} - c, v {d, e, U} - c, v {V, Y, U}, v {X, V, U}⟩

noncomputable def redw (v : Finset (Fin 6) → ℝ) (c : ℝ) (X V Y U : Fin 6) :
    Finset (Fin 4) → ℝ :=
  fun P => if P = univ then 1 - c else v (P.image (VNM.Type13L.lab4 X V Y U))

/-- The set `W` of Theorem K at total `c`, width `27a/25`. -/
noncomputable def WK (v : Finset (Fin 6) → ℝ) (a c : ℝ) (d e X V Y U : Fin 6) :
    Set (Fin 4 → ℝ) :=
  Ktext (red v c d e X V Y U)
    (Walls3.phi (1 / 4) (27 * a / 25) (alpha (red v c d e X V Y U)) (beta (red v c d e X V Y U)))
    (alpha (red v c d e X V Y U)) (beta (red v c d e X V Y U))

/-- What both routes need. -/
structure Frame (v : Finset (Fin 6) → ℝ) (a b ε : ℝ) (d e X V Y U : Fin 6) : Prop where
  S : Setting v a b ε
  a15 : a ≤ 1 / 15
  ε25 : ε ≤ a / 25
  lo : 3 * a / 4 ≤ b
  hi : b ≤ 3 * a / 2 + 5 * ε
  L : Lab0 d e X V Y U
  eX : St v {d, e, X}
  eY : St v {d, e, Y}
  eU : ¬ St v {d, e, U}
  eV : ¬ St v {d, e, V}

variable (F : Frame v a b ε d e X V Y U)
include F

lemma Frame.facts : (b - ε ≤ v {d, e, V} ∧ v {d, e, V} ≤ b + ε) ∧
    (b - ε ≤ v {d, e, U} ∧ v {d, e, U} ≤ b + ε) ∧ (a - ε ≤ v {V, U} ∧ v {V, U} ≤ a + ε) ∧
    v {V, Y, U} ≤ b + ε ∧ v {X, V, U} ≤ b + ε := by
  have S := F.S
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩⟩ := F.L
  obtain ⟨cX, cV, cY, cU⟩ := VNM.Type13L.compl4 S F.L.ne F.L.out
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have sX := S.strong _ (k3 X Xd Xe) F.eX
  have sY := S.strong _ (k3 Y Yd Ye) F.eY
  have wU := S.weak _ (k3 U Ud Ue) F.eU
  have wV := S.weak _ (k3 V Vd Ve) F.eV
  have vu := S.pair V U VU
  refine ⟨⟨wV.1, wV.2⟩, ⟨wU.1, wU.2⟩, ⟨vu.1, vu.2⟩, ?_, ?_⟩
  · rw [cX]; linarith [sX.1]
  · rw [cY]; linarith [sY.1]

lemma Frame.cb : b - a / 2 - 3 * ε / 2 ≤ cK v d e V U ∧ cK v d e V U ≤ b - a / 2 + 3 * ε / 2 := by
  obtain ⟨w1, w2, w3, _, _⟩ := F.facts
  unfold cK
  constructor <;> linarith [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2]

lemma Frame.hyp : Hyp (red v (cK v d e V U) d e X V Y U) (1 / 4) (27 * a / 25)
    (Walls3.phi (1 / 4) (27 * a / 25) (alpha (red v (cK v d e V U) d e X V Y U))
      (beta (red v (cK v d e V U) d e X V Y U)))
    (alpha (red v (cK v d e V U) d e X V Y U)) (beta (red v (cK v d e V U) d e X V Y U)) := by
  have S := F.S
  have a0 := S.a0
  have ε0 := S.ε0
  have a15 := F.a15
  have ε25 := F.ε25
  have lo := F.lo
  have hi := F.hi
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, _⟩ := F.L
  obtain ⟨w1, w2, w3, r0, r3⟩ := F.facts
  obtain ⟨c1, c2⟩ := F.cb
  have xv := S.pair X V XV
  have xy := S.pair X Y XY
  have xu := S.pair X U XU
  have vy := S.pair V Y VY
  have yu := S.pair Y U YU
  have h1a : a / 2 - 3 * ε / 2 ≤ v {d, e, V} - cK v d e V U := by
    unfold cK; linarith [w1.1, w2.2, w3.1]
  have h1b : v {d, e, V} - cK v d e V U ≤ a / 2 + 3 * ε / 2 := by
    unfold cK; linarith [w1.2, w2.1, w3.2]
  have h2a : a / 2 - 3 * ε / 2 ≤ v {d, e, U} - cK v d e V U := by
    unfold cK; linarith [w2.1, w1.2, w3.1]
  have h2b : v {d, e, U} - cK v d e V U ≤ a / 2 + 3 * ε / 2 := by
    unfold cK; linarith [w2.2, w1.1, w3.2]
  have kap : v {V, U} = (v {d, e, V} - cK v d e V U) + (v {d, e, U} - cK v d e V U) := by
    unfold cK; ring
  have g : G0 (red v (cK v d e V U) d e X V Y U) (1 / 4) (27 * a / 25) := by
    set c := cK v d e V U with hc
    constructor <;> try dsimp only [red]
    case h10 => linarith
    case h20 => linarith
    case wd0 => linarith
    case gwD => linarith
    case gwq => linarith
    case g1 => exact kap.le
    case g3a => linarith [xv.2]
    case g3b => linarith [xy.2]
    case g3c => linarith [xu.2]
    case g3d => linarith [vy.2]
    case g3e => linarith [w3.2]
    case g3f => linarith [yu.2]
    case g3g => linarith
    case g3h => linarith
    case g4a => rw [abs_le]; constructor <;> linarith [xv.1, xv.2, xu.1, xu.2]
    case g4b => rw [abs_le]; constructor <;> linarith [vy.1, vy.2, yu.1, yu.2]
    case g4c => rw [abs_le]; constructor <;> linarith
    case g5a => linarith
    case g5b => linarith
    case g5c => linarith
    case g5d => linarith
    case g6a => linarith [xv.2]
    case g6b => linarith [xy.2]
    case g6c => linarith [xu.2]
    case g6d => linarith [vy.2]
    case g6e => linarith [w3.2]
    case g6f => linarith [yu.2]
    case g6g => linarith
    case g6h => linarith
  exact ⟨g, kap, phi_ok _ _ _ _ _ g.wd0 g.gwD, or4 _⟩

lemma Frame.game : Game (red v (cK v d e V U) d e X V Y U) (redw v (cK v d e V U) X V Y U) := by
  have S := F.S
  have zero : ∀ i, v {i} = 0 := S.zero
  obtain ⟨cX, cV, cY, cU⟩ := VNM.Type13L.compl4 S F.L.ne F.L.out
  set c := cK v d e V U with hc
  have im : ∀ P : Finset (Fin 4), P ≠ univ →
      redw v c X V Y U P = v (P.image (VNM.Type13L.lab4 X V Y U)) := fun P h => if_neg h
  have l0 : VNM.Type13L.lab4 X V Y U 0 = X := rfl
  have l1 : VNM.Type13L.lab4 X V Y U 1 = V := rfl
  have l2 : VNM.Type13L.lab4 X V Y U 2 = Y := rfl
  have l3 : VNM.Type13L.lab4 X V Y U 3 = U := rfl
  constructor
  case single =>
    intro i
    have ne : ({i} : Finset (Fin 4)) ≠ univ := fun h => by
      have k := congrArg Finset.card h
      rw [card_singleton] at k
      exact absurd k (by decide)
    rw [im _ ne, image_singleton, zero]
  case all => exact if_pos rfl
  case xv => rw [im _ (by decide), image_insert, image_singleton, l0, l1]; rfl
  case xy => rw [im _ (by decide), image_insert, image_singleton, l0, l2]; rfl
  case xu => rw [im _ (by decide), image_insert, image_singleton, l0, l3]; rfl
  case vy => rw [im _ (by decide), image_insert, image_singleton, l1, l2]; rfl
  case vu => rw [im _ (by decide), image_insert, image_singleton, l1, l3]; rfl
  case yu => rw [im _ (by decide), image_insert, image_singleton, l2, l3]; rfl
  case tu =>
    rw [im _ (by decide), image_insert, image_insert, image_singleton, l0, l1, l2, cU]
    show _ = 1 - c - (v {d, e, U} - c)
    ring
  case tv =>
    rw [im _ (by decide), image_insert, image_insert, image_singleton, l0, l2, l3, cV]
    show _ = 1 - c - (v {d, e, V} - c)
    ring
  case tx => rw [im _ (by decide), image_insert, image_insert, image_singleton, l1, l2, l3]; rfl
  case ty => rw [im _ (by decide), image_insert, image_insert, image_singleton, l0, l1, l3]; rfl

/-- The six-player set from the underpaid step. -/
lemma Frame.six {cd : ℝ} (cd0 : 0 ≤ cd) (cdc : cd ≤ cK v d e V U)
    (under : ∀ z : Fin 4 → ℝ, (∀ i, 0 ≤ z i) → ∀ zd ze : ℝ, 0 ≤ zd → 0 ≤ ze →
      zd + ze + (z 0 + z 1 + z 2 + z 3) = 1 → 1 - cK v d e V U ≤ z 0 + z 1 + z 2 + z 3 →
      (zd < cd ∨ ze < cK v d e V U - cd) →
      Und (WK v a (cK v d e V U) d e X V Y U) (redw v (cK v d e V U) X V Y U)
        (fun P => v (insert d (P.image (VNM.Type13L.lab4 X V Y U))))
        (fun P => v (insert e (P.image (VNM.Type13L.lab4 X V Y U))))
        cd (cK v d e V U - cd) z zd ze) :
    IsStable v (S6 d e X V Y U cd (cK v d e V U - cd) (WK v a (cK v d e V U) d e X V Y U)) := by
  have H := F.hyp
  have W := F.game
  have E : WK v a (cK v d e V U) d e X V Y U = K (red v (cK v d e V U) d e X V Y U)
      (Walls3.phi (1 / 4) (27 * a / 25) (alpha (red v (cK v d e V U) d e X V Y U))
        (beta (red v (cK v d e V U) d e X V Y U)))
      (alpha (red v (cK v d e V U) d e X V Y U)) (beta (red v (cK v d e V U) d e X V Y U)) :=
    K_eq_text H
  have st : IsStable (redw v (cK v d e V U) X V Y U) (WK v a (cK v d e V U) d e X V Y U) := by
    rw [E]; exact stable W H
  refine VNM.Assembly.stable F.L F.S.zero cd0 cdc (w := redw v (cK v d e V U) X V Y U)
    (fun P h => if_neg h) (if_pos rfl) F.S.one (fun s s0 low => ?_) st (fun z z0 sum und low => ?_)
  · rw [E]
    exact raise W H s0 low
  · rw [Fin.sum_univ_four] at sum low
    exact under _ (fun i => z0 _) _ _ (z0 d) (z0 e) sum low und

omit F

/-- **Theorem K, route N**: `{x_d = c, x_e = 0} × W` is stable. -/
theorem routeN_stable (F : Frame v a b ε d e X V Y U) (XY : St v {d, X, Y}) (UV : St v {d, U, V}) :
    IsStable v (S6 d e X V Y U (cK v d e V U) (cK v d e V U - cK v d e V U)
      (WK v a (cK v d e V U) d e X V Y U)) := by
  have S := F.S
  have a0 := S.a0
  have ε0 := S.ε0
  have a15 := F.a15
  have ε25 := F.ε25
  have lo := F.lo
  have hi := F.hi
  obtain ⟨⟨de, XVn, XYn, XUn, VYn, VUn, YUn⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩⟩ := F.L
  obtain ⟨c1, c2⟩ := F.cb
  obtain ⟨w1, w2, w3, _, _⟩ := F.facts
  have H := F.hyp
  have W := F.game
  have c0 : 0 ≤ cK v d e V U := by linarith
  have xv := S.pair X V XVn
  have xy := S.pair X Y XYn
  have xu := S.pair X U XUn
  have vy := S.pair V Y VYn
  have yu := S.pair Y U YUn
  have dXY := S.strong _ (card3 Xd.symm Yd.symm XYn) XY
  have dUV := S.strong _ (card3 Ud.symm Vd.symm VUn.symm) UV
  refine F.six c0 le_rfl fun z z0 zd ze zd0 ze0 sum big und => ?_
  have und' : zd < cK v d e V U := by
    rcases und with h | h
    · exact h
    · linarith
  rw [show cK v d e V U - cK v d e V U = 0 by ring]
  unfold WK
  rw [K_eq_text H]
  set c := cK v d e V U with hc
  have h1 : (red v c d e X V Y U).h1 ≤ 27 * a / 25 := by
    show v {d, e, V} - c ≤ 27 * a / 25
    have : v {d, e, V} - c ≤ a / 2 + 3 * ε / 2 := by
      rw [hc]; unfold cK; linarith [w1.2, w2.1, w3.2]
    linarith
  have h2 : (red v c d e X V Y U).h2 ≤ 27 * a / 25 := by
    show v {d, e, U} - c ≤ 27 * a / 25
    have : v {d, e, U} - c ≤ a / 2 + 3 * ε / 2 := by
      rw [hc]; unfold cK; linarith [w2.2, w1.1, w3.2]
    linarith
  refine underN (bb := b + ε) H (ph_phi (red v c d e X V Y U) H.g.wd0 H.g.gwD)
    ⟨show v {X, V} ≤ _ by linarith [xv.2], show v {X, Y} ≤ _ by linarith [xy.2],
      show v {X, U} ≤ _ by linarith [xu.2], show v {V, Y} ≤ _ by linarith [vy.2],
      show v {V, U} ≤ _ by linarith [w3.2], show v {Y, U} ≤ _ by linarith [yu.2]⟩
    ⟨h1, h2⟩ rfl c0 (by linarith) (by linarith) (by linarith) ?_ ?_ z0 und' (by linarith)
  · show 1 - (b + ε) ≤ v (insert d (image (VNM.Type13L.lab4 X V Y U) {0, 2}))
    rw [image_insert, image_singleton]
    show 1 - (b + ε) ≤ v {d, X, Y}
    linarith [dXY.1]
  · show 1 - (b + ε) ≤ v (insert d (image (VNM.Type13L.lab4 X V Y U) {1, 3}))
    rw [image_insert, image_singleton]
    show 1 - (b + ε) ≤ v {d, V, U}
    rw [show ({d, V, U} : Finset (Fin 6)) = {d, U, V} by rw [pair_comm V U]]
    linarith [dUV.1]

/-- The payment to `d` in route O. -/
noncomputable def cdO (a ε c : ℝ) : ℝ := if c < a - ε then c else 191 * a / 200

/-- **Theorem K, route O**: `{x_d = c_d, x_e = c - c_d} × W` is stable. -/
theorem routeO_stable (F : Frame v a b ε d e X V Y U) (XU : St v {d, X, U})
    (YV : St v {d, Y, V}) (UV : St v {d, U, V}) (XYw : ¬ St v {d, X, Y}) :
    IsStable v (S6 d e X V Y U (cdO a ε (cK v d e V U))
      (cK v d e V U - cdO a ε (cK v d e V U)) (WK v a (cK v d e V U) d e X V Y U)) := by
  have S := F.S
  have a0 := S.a0
  have ε0 := S.ε0
  have a15 := F.a15
  have ε25 := F.ε25
  have lo := F.lo
  have hi := F.hi
  obtain ⟨⟨de, XVn, XYn, XUn, VYn, VUn, YUn⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩⟩ := F.L
  obtain ⟨c1, c2⟩ := F.cb
  obtain ⟨w1, w2, w3, _, _⟩ := F.facts
  have H := F.hyp
  have W := F.game
  have c0 : 0 ≤ cK v d e V U := by linarith
  have xv := S.pair X V XVn
  have xy := S.pair X Y XYn
  have xu := S.pair X U XUn
  have vy := S.pair V Y VYn
  have yu := S.pair Y U YUn
  have dX := S.pair d X Xd.symm
  have dY := S.pair d Y Yd.symm
  have eX := S.pair e X Xe.symm
  have eY := S.pair e Y Ye.symm
  have dXU := S.strong _ (card3 Xd.symm Ud.symm XUn) XU
  have dYV := S.strong _ (card3 Yd.symm Vd.symm VYn.symm) YV
  have dUV := S.strong _ (card3 Ud.symm Vd.symm VUn.symm) UV
  have dXY := S.weak _ (card3 Xd.symm Yd.symm XYn) XYw
  -- the two triples through `e`
  have compl : ∀ A B : Finset (Fin 6), Aᶜ = B → v B = 1 - v A := fun A B h => by
    have := S.cs A
    rw [h] at this
    have := S.one
    linarith
  have six : ∀ i1 i2 i3 i4 i5 i6 : Fin 6, [i1, i2, i3, i4, i5, i6].Nodup →
      ({i1, i2, i3} : Finset (Fin 6))ᶜ = {i4, i5, i6} := by decide
  have nd : [d, e, X, V, Y, U].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨de, Xd.symm, Vd.symm, Yd.symm, Ud.symm⟩, ⟨Xe.symm, Ve.symm, Ye.symm, Ue.symm⟩,
      ⟨XVn, XYn, XUn⟩, ⟨VYn, VUn⟩, YUn⟩
  have perm : ∀ l : List (Fin 6), l.Perm [d, e, X, V, Y, U] → l.Nodup := fun l h =>
    h.nodup_iff.2 nd
  have eVU : v {e, V, U} = 1 - v {d, X, Y} := by
    refine compl _ _ (six d X Y e V U (perm _ ?_))
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil]
    ring
  have eXY : v {e, X, Y} = 1 - v {d, V, U} := by
    refine compl _ _ (six d V U e X Y (perm _ ?_))
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil]
    ring
  have dVU : v {d, V, U} = v {d, U, V} := by rw [pair_comm V U]
  set c := cK v d e V U with hc
  have cd1 : cdO a ε c ≤ c := by
    unfold cdO; split_ifs <;> linarith
  have cd0 : 0 ≤ cdO a ε c := by
    unfold cdO; split_ifs <;> linarith
  refine F.six cd0 cd1 fun z z0 zd ze zd0 ze0 sum big und => ?_
  unfold WK
  rw [K_eq_text H]
  simp only [← hc] at sum big und H W ⊢
  have h1 : (red v c d e X V Y U).h1 ≤ 27 * a / 25 := by
    show v {d, e, V} - c ≤ 27 * a / 25
    have : v {d, e, V} - c ≤ a / 2 + 3 * ε / 2 := by
      rw [hc]; unfold cK; linarith [w1.2, w2.1, w3.2]
    linarith
  have h2 : (red v c d e X V Y U).h2 ≤ 27 * a / 25 := by
    show v {d, e, U} - c ≤ 27 * a / 25
    have : v {d, e, U} - c ≤ a / 2 + 3 * ε / 2 := by
      rw [hc]; unfold cK; linarith [w2.2, w1.1, w3.2]
    linarith
  have i1 : ∀ (k : Fin 6) (i : Fin 4), insert k (image (VNM.Type13L.lab4 X V Y U) {i}) =
      {k, VNM.Type13L.lab4 X V Y U i} := fun k i => by rw [image_singleton]
  have i2 : ∀ (k : Fin 6) (i j : Fin 4), insert k (image (VNM.Type13L.lab4 X V Y U) {i, j}) =
      {k, VNM.Type13L.lab4 X V Y U i, VNM.Type13L.lab4 X V Y U j} := fun k i j => by
    rw [image_insert, image_singleton]
  refine underO (bb := b + ε) (m := a - ε) W H (ph_phi (red v c d e X V Y U) H.g.wd0 H.g.gwD) ?_ z0 zd0 ze0 sum big
    und
  constructor
  case pw =>
    exact ⟨show v {X, V} ≤ _ by linarith [xv.2], show v {X, Y} ≤ _ by linarith [xy.2],
      show v {X, U} ≤ _ by linarith [xu.2], show v {V, Y} ≤ _ by linarith [vy.2],
      show v {V, U} ≤ _ by linarith [w3.2], show v {Y, U} ≤ _ by linarith [yu.2]⟩
  case pm => exact xy.1
  case hw => exact ⟨h1, h2⟩
  case qc => rfl
  case cd0 => exact cd0
  case cdc => exact cd1
  case cdm =>
    show cdO a ε c < v {X, Y}
    unfold cdO; split_ifs <;> linarith [xy.1]
  case cdw => unfold cdO; split_ifs <;> linarith
  case cw => linarith
  case c9 => linarith
  case w8 => linarith
  case bb12 => linarith
  case d0 => rw [i1]; exact dX.1
  case d2 => rw [i1]; exact dY.1
  case d13 =>
    rw [i2]
    show 1 - (b + ε) ≤ v {d, V, U}
    rw [dVU]; linarith [dUV.1]
  case d03 => rw [i2]; show 1 - (b + ε) ≤ v {d, X, U}; linarith [dXU.1]
  case d21 => rw [i2]; show 1 - (b + ε) ≤ v {d, Y, V}; linarith [dYV.1]
  case e0 => rw [i1]; exact eX.1
  case e2 => rw [i1]; exact eY.1
  case e13 =>
    rw [i2]
    show 1 - (b + ε) ≤ v {e, V, U}
    rw [eVU]; linarith [dXY.2]
  case e02 =>
    rw [i2]
    show v {e, X, Y} ≤ 1 / 2
    rw [eXY, dVU]; linarith [dUV.1]
  case pos =>
    intro h
    have ecd : cdO a ε c = 191 * a / 200 := by
      unfold cdO at h ⊢
      split_ifs at h ⊢
      · exact absurd h (lt_irrefl _)
      · rfl
    have big' : ¬ c < a - ε := fun k => by
      rw [cdO, if_pos k] at h
      exact lt_irrefl _ h
    rw [ecd, i2]
    show v {X, Y} + 2 * (c - 191 * a / 200) < v {e, X, Y} ∧ _
    rw [eXY, dVU]
    refine ⟨by linarith [dUV.2, xy.2], by linarith, by linarith, by linarith, ?_⟩
    show b + ε ≤ 191 * a / 200 + v {X, Y}
    linarith [xy.1]

/-! ## The labelling -/

/-- Route N on a system of the finite table: `deX, deY, dXY, duv` strong, `deu, dev` weak. -/
def routeN (m : ℕ) : Bool :=
  let s := fun i j k : Fin 6 => bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ))
  (List.finRange 6).any fun d => (List.finRange 6).any fun e => d != e &&
    (List.finRange 6).any fun X => X != d && X != e && s d e X &&
    (List.finRange 6).any fun Y => Y != d && Y != e && Y != X && s d e Y && s d X Y &&
    (List.finRange 6).any fun V => V != d && V != e && V != X && V != Y && !s d e V &&
    (List.finRange 6).any fun U => U != d && U != e && U != X && U != Y && U != V &&
      !s d e U && s d U V

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table : ((List.range 1024).all fun m =>
    hasQ m || hasFour m || isDesign m || routeN m) = true := by decide

lemma routeN_lab (S : Setting v a b ε) (nF : ¬ HasFour v) (nQ : ¬ HasQ v) (nD : ¬ Design v) :
    ∃ d e X V Y U, VNM.Types81112.Lab v d e X V Y U := by
  obtain ⟨m, mlt, strong⟩ := system S
  have msk : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = true ↔ St v {i, j, k}) := by
    intro i j k ij ik jk
    have : mask {i, j, k} = 2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ) := by
      unfold mask
      rw [sum_insert (by simp [ij, ik]), sum_pair jk, add_assoc]
    rw [← this]
    exact strong _ (card3 ij ik jk)
  have t := List.all_eq_true.1 table m (List.mem_range.2 mlt)
  simp only [Bool.or_eq_true] at t
  rcases t with ((q | f) | ds) | r
  · exfalso
    apply nQ
    unfold hasQ at q
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, forall_const] at q
    obtain ⟨d, e, de, h⟩ := q
    have four : ∀ d e : Fin 6, d < e → ((univ.erase d).erase e).card = 4 := by decide
    have three : ∀ d e k : Fin 6, d < e → k ∈ (univ.erase d).erase e →
        (((univ.erase d).erase e).erase k).card = 3 := by decide
    refine ⟨(univ.erase d).erase e, four d e de, fun k hk => ?_⟩
    have nk : ¬ (k = d ∨ k = e) := by
      rw [mem_erase, mem_erase] at hk
      exact not_or.2 ⟨hk.2.1, hk.1⟩
    rcases h k with h' | h'
    · exact absurd h' nk
    exact (strong _ (three d e k de hk)).1 h'
  · exfalso
    apply nF
    unfold hasFour at f
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at f
    obtain ⟨d, e, de, h⟩ := f
    refine ⟨d, e, de, fun t td te => (msk d e t de td.symm te.symm).1 ?_⟩
    have all : ∀ d e : Fin 6, d ≠ e → ((List.finRange 6).filter fun t =>
        t != d && t != e).length = 4 := by decide
    unfold deg at h
    have sub : ((List.finRange 6).filter fun t => t != d && t != e &&
          bit m (2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (t : ℕ))) =
        ((List.finRange 6).filter fun t => t != d && t != e) := by
      refine List.Sublist.eq_of_length ?_ (by rw [h, all d e de])
      refine List.monotone_filter_right _ fun x hx => ?_
      simp only [Bool.and_eq_true] at hx ⊢
      exact hx.1
    have mem : t ∈ (List.finRange 6).filter fun t => t != d && t != e := by
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, by simp [td, te]⟩
    rw [← sub, List.mem_filter] at mem
    have := mem.2
    simp only [Bool.and_eq_true] at this
    exact this.2
  · exfalso
    apply nD
    intro i j ij
    unfold isDesign at ds
    rw [List.all_eq_true] at ds
    have h := List.all_eq_true.1 (ds i (List.mem_finRange _)) j (List.mem_finRange _)
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with h | h
    · exact absurd h ij
    rw [← h]
    unfold deg sdeg
    have nd : ((List.finRange 6).filter fun t =>
        t != i && t != j && bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (t : ℕ))).Nodup :=
      (List.nodup_finRange 6).filter _
    rw [← List.toFinset_card_of_nodup nd]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, Bool.and_eq_true, bne_iff_ne]
    rw [and_assoc]
    exact and_congr_right fun ti => and_congr_right fun tj =>
      (msk i j t ij (Ne.symm ti) (Ne.symm tj)).symm
  · unfold routeN at r
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
      Bool.not_eq_true'] at r
    obtain ⟨d, e, de, X, ⟨⟨Xd, Xe⟩, sX⟩, Y, ⟨⟨⟨⟨Yd, Ye⟩, YX⟩, sY⟩, sXY⟩, V,
      ⟨⟨⟨⟨Vd, Ve⟩, VX⟩, VY⟩, wV⟩, U, ⟨⟨⟨⟨⟨Ud, Ue⟩, UX⟩, UY⟩, UV⟩, wU⟩, sUV⟩ := r
    have weak : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
        bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = false → ¬ St v {i, j, k} :=
      fun i j k ij ik jk h s => by
        rw [(msk i j k ij ik jk).2 s] at h
        exact Bool.noConfusion h
    exact ⟨d, e, X, V, Y, U,
      ⟨⟨de, VX.symm, YX.symm, UX.symm, VY, UV.symm, UY.symm⟩,
        ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩,
        (msk d e X de Xd.symm Xe.symm).1 sX, (msk d e Y de Yd.symm Ye.symm).1 sY,
        weak d e U de Ud.symm Ue.symm wU, weak d e V de Vd.symm Ve.symm wV,
        (msk d X Y Xd.symm Yd.symm YX.symm).1 sXY, (msk d U V Ud.symm Vd.symm UV).1 sUV⟩⟩

/-! ## The whole near-equal statement -/

/-- **Every near-equal six-player game has a stable set**, for every `b` with `b + ε ≤ 1/2`. -/
theorem near_equal6 (h : VNM.NearEqualAll.Near v a b ε) (a0 : 0 < a) (a15 : a ≤ 1 / 15)
    (ε30 : ε ≤ a / 30) (bε : b + ε ≤ 1 / 2) : Solvable v := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h.pairs {0, 1} (by decide))
  have ε25 : ε ≤ a / 25 := by linarith
  by_cases low : b < 3 * a / 2 ∧ 13 * ε ≤ 3 * a / 2 - b
  · exact VNM.Strip.joint h a0 a15 ε25 bε (Or.inr (Or.inr (Or.inr (Or.inl low))))
  by_cases high : 2 * a + 5 * ε < b
  · exact VNM.Strip.joint h a0 a15 ε25 bε (Or.inr (Or.inr (Or.inr (Or.inr high))))
  by_cases hF : HasFour v
  · exact VNM.Strip.joint h a0 a15 ε25 bε (Or.inl hF)
  by_cases hQ : HasQ v
  · exact VNM.Strip.joint h a0 a15 ε25 bε (Or.inr (Or.inl ⟨hQ, ε30⟩))
  have lo : 3 * a / 4 ≤ b := by
    by_contra k
    rw [not_le] at k
    exact low ⟨by linarith, by linarith⟩
  rw [not_lt] at high
  have S : Setting v a b ε := ⟨h, a0, by linarith, by linarith, bε⟩
  have b5 : b ≤ 1 / 5 := by linarith
  by_cases Ds : Design v
  · by_cases mid : b ≤ 3 * a / 2 + 5 * ε
    · obtain ⟨X, V, Y, U, Lb, _⟩ := VNM.Type13.labelled S Ds 0 1 (by decide)
      have F : Frame v a b ε 0 1 X V Y U :=
        ⟨S, a15, ε25, lo, mid, ⟨Lb.ne, Lb.out⟩, Lb.eX, Lb.eY, Lb.eU, Lb.eV⟩
      exact ⟨_, routeO_stable F Lb.XU Lb.YV Lb.UV Lb.XY⟩
    · rw [not_le] at mid
      exact VNM.Type13L.solvable35 ⟨S, a15, ε25, by linarith⟩ (by linarith) Ds
  obtain ⟨d, e, X, V, Y, U, Lb⟩ := routeN_lab S hF hQ Ds
  by_cases mid : b ≤ 3 * a / 2 + 5 * ε
  · have F : Frame v a b ε d e X V Y U :=
      ⟨S, a15, ε25, lo, mid, ⟨Lb.ne, Lb.out⟩, Lb.eX, Lb.eY, Lb.eU, Lb.eV⟩
    exact ⟨_, routeN_stable F Lb.XY Lb.UV⟩
  · rw [not_le] at mid
    have N : VNM.Type13L.Game13 v a b ε := ⟨⟨S, a15, ε25, by linarith⟩, mid.le⟩
    have pc := S.pair d e Lb.ne.1
    refine ⟨_, VNM.Types81112.stable N.toGame13B b5 Lb (VNM.Types81112.worthB_lab N Lb)
      (wd := v {d, e} + a / 100) ?_ ?_⟩
    · linarith
    · linarith [pc.2]

end VNM.ThmK

#print axioms VNM.ThmK.routeN_stable
#print axioms VNM.ThmK.routeO_stable
#print axioms VNM.ThmK.near_equal6
