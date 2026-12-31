import NearEqualGeneral

/-!
EXISTENCE-v38, App. D s. 15, Route N. The set `{x_1 = p, x_5 = 0} × W` of s. 14 is stable under
H2-H5, `3p + 6A < 1` and `v{2,4,5}, v{0,3,5} ≤ 2A`. H1, H6 and (O) are not used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.RouteN

open VNM.NearEqualGeneral VNM.NearEqualGeneral.G
open VNM.NearEqual (T t0 t2 t3 t4 c pack sumT)

/-- H2-H5 for the worths `g`. -/
structure H25 (g : G) : Prop where
  H2 : 0 < g.kap
  H3a : g.du < g.kap
  H3b : g.dv < g.kap
  H3c : g.du ≤ g.h1
  H3d : g.dv ≤ g.h2
  H4a : g.f1 < g.wm
  H4b : g.f2 < g.wm
  H4c : g.A < 2 * g.wm
  H5a : g.r0 < g.wm + 2 * g.f2
  H5b : g.r0 < g.a23 + g.h2
  H5c : g.r0 < g.a34 + g.h1
  H5d : g.r3 < g.wm + 2 * g.f1
  H5e : g.r3 < g.a04 + g.h1
  H5f : g.r3 < g.a02 + g.h2

/-- With `3p + 6A < 1` these give everything parts (ii), (iii) use. -/
lemma H25.core {g : G} (H : H25 g) (p0 : 0 ≤ g.p) (N : 3 * g.p + 6 * g.A < 1) : g.Core := by
  have w2 : g.wm ≤ g.a02 := (min_le_left _ _).trans (min_le_left _ _)
  have wA : g.wm ≤ g.A := w2.trans (le_max_left _ _)
  refine ⟨H.H2, H.H3a, H.H3b, H.H3c, H.H3d, H.H4a, H.H4b, H.H4c, H.H5a, H.H5b, H.H5c, H.H5d,
    H.H5e, H.H5f, ?_⟩
  unfold G.q
  linarith

variable {v : Finset (Fin 6) → ℝ}

/-- **Route N.** -/
theorem stable (sa : Superadditive v) (z : ZeroNormalised v) (cs : ConstantSum v)
    (one : v univ = 1) (p : ℝ) (p0 : 0 ≤ p) (H : H25 (parc v p))
    (N : 3 * p + 6 * (parc v p).A < 1)
    (r245 : v {2, 4, 5} ≤ 2 * (parc v p).A) (r035 : v {0, 3, 5} ≤ 2 * (parc v p).A) :
    IsStable v (Product.lifted T (c p) (WW (parc v p))) := by
  set g := parc v p with hg
  have gp : g.p = p := rfl
  have gq : g.q = 1 - p := rfl
  have K : g.Core := H.core p0 N
  have two : ∀ (S : Finset (Fin 6)) (i : Fin 6) (U : Finset (Fin 6)), Disjoint S {i} →
      S ∪ {i} = U → v S ≤ v U := fun S i U d e => by
    have := sa S {i} d
    rw [z, add_zero, e] at this; exact this
  have du0 : 0 ≤ g.du := le_max_left _ _
  have dv0 : 0 ≤ g.dv := le_max_left _ _
  have B : g.Basic := ⟨p0, du0.trans K.H3c, dv0.trans K.H3d,
    two {2, 3} 5 {2, 3, 5} (by decide) (by decide),
    two {0, 4} 5 {0, 4, 5} (by decide) (by decide)⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -⟩ := G.nums B K
  have H4a := K.H4a
  have H4b := K.H4b
  have H4c := K.H4c
  have M : v (univ.erase 5) = v univ := by
    have := cs {5}
    rw [z, zero_add, show ({5} : Finset (Fin 6))ᶜ = univ.erase 5 by decide] at this
    exact this
  refine FreePayment.free_payment v T z sa (by rw [one]; exact zero_le_one) 1 5 (by decide)
    (by decide) M p p0 (c p) rfl (core_empty one p K) (WW g) (W_stable z one p B K) ?_
  intro y y0 lo hi
  rw [one, sumT] at lo hi
  have h0 := y0 t0
  have h2 := y0 t2
  have h3 := y0 t3
  have h4 := y0 t4
  have val03 : v {1, 0, 3} = 1 - v {2, 4, 5} := by
    have := cs {2, 4, 5}
    rw [show ({2, 4, 5} : Finset (Fin 6))ᶜ = {1, 0, 3} by decide, one] at this
    linarith
  have val24 : v {1, 4, 2} = 1 - v {0, 3, 5} := by
    have := cs {0, 3, 5}
    rw [show ({0, 3, 5} : Finset (Fin 6))ᶜ = {1, 4, 2} by decide, one] at this
    linarith
  by_cases f : y t0 + y t3 < g.q - 2 * g.A
  · -- the pair `{0,3}`
    set S := max g.a03 (y t0 + y t3 + (g.q - 2 * g.A - y t0 - y t3) / 2) with hS
    have S1 : g.a03 ≤ S := le_max_left _ _
    have S2 : y t0 + y t3 < S := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have S3 : S ≤ g.q - 2 * g.A := max_le (by linarith) (by linarith)
    set X := y t0 + (S - y t0 - y t3) / 2 with hX
    set Y := y t3 + (S - y t0 - y t3) / 2 with hY
    have XY : X + Y = S := by linarith
    have X0 : 0 ≤ X := by linarith
    have Y0 : 0 ≤ Y := by linarith
    have l1 : lu g X Y ≤ g.A := max_le (by linarith) (max_le (by linarith) (by linarith))
    have l2 : lv g X Y ≤ g.A := max_le (by linarith) (max_le (by linarith) (by linarith))
    obtain ⟨v', u, h⟩ := surf_point (g := g) X Y X0 Y0 (by linarith) (by linarith)
    have hx : pack X v' Y u ∈ WW g := Or.inl h
    refine ⟨pack X v' Y u, hx, {t0, t3}, insert_nonempty _ _, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · show y t0 < X
        linarith
      · rw [mem_singleton.1 hi]
        show y t3 < Y
        linarith
    · rw [sum_pair (by decide), sub_proper p _ {0, 3} (by decide) (by decide),
        show insert (1 : Fin 6) (({t0, t3} : Finset T).map (Function.Embedding.subtype _))
          = {1, 0, 3} by decide, val03]
      show X + Y ≤ max g.a03 (1 - v {2, 4, 5} - p)
      rw [XY]
      exact max_le (le_max_left _ _) (le_max_of_le_right (by linarith))
  · -- the pair `{2,4}`
    rw [not_lt] at f
    set w := g.q / 2 - g.A with hw
    have Aw : g.A < w := by linarith
    have zs : y t2 + y t4 < w := by linarith
    have l1 : lu g g.A g.A ≤ g.A := max_le (by linarith) (max_le (by linarith) (by linarith))
    have l2 : lv g g.A g.A ≤ g.A := max_le (by linarith) (max_le (by linarith) (by linarith))
    have h : Surf g g.A w g.A w := by
      refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith⟩
      have δ : max (-g.wm) (min g.wm (g.A - g.A)) = 0 := by
        rw [sub_self, min_eq_right n1.le, max_eq_right (by linarith)]
      have m : (g.q - g.A - g.A + 0) / 2 = w := by linarith
      rw [δ, m, min_eq_right (by linarith), max_eq_right (by linarith)]
    have hx : pack g.A w g.A w ∈ WW g := Or.inl h
    refine ⟨pack g.A w g.A w, hx, {t4, t2}, insert_nonempty _ _, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · show y t4 < w
        linarith
      · rw [mem_singleton.1 hi]
        show y t2 < w
        linarith
    · rw [sum_pair (by decide), sub_proper p _ {2, 4} (by decide) (by decide),
        show insert (1 : Fin 6) (({t4, t2} : Finset T).map (Function.Embedding.subtype _))
          = {1, 4, 2} by decide, val24]
      show w + w ≤ max g.a24 (1 - v {0, 3, 5} - p)
      exact le_max_of_le_right (by linarith)

theorem solvable (sa : Superadditive v) (z : ZeroNormalised v) (cs : ConstantSum v)
    (one : v univ = 1) (p : ℝ) (p0 : 0 ≤ p) (H : H25 (parc v p))
    (N : 3 * p + 6 * (parc v p).A < 1)
    (r245 : v {2, 4, 5} ≤ 2 * (parc v p).A) (r035 : v {0, 3, 5} ≤ 2 * (parc v p).A) :
    Solvable v :=
  ⟨_, stable sa z cs one p p0 H N r245 r035⟩

end VNM.RouteN

#print axioms VNM.RouteN.stable
#print axioms VNM.RouteN.solvable
