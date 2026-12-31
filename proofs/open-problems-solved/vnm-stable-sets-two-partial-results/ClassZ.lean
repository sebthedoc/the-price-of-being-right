import KSix

/-!
EXISTENCE v63, Appendix Z: an explicit class, route N, total `c = (v(dev) + v(deu) - v(vu)) / 2`.
`T = (X, V, Y, U) = (0, 1, 2, 3)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.ClassZ

open VNM.Shape VNM.Walls VNM.Walls3 VNM.ThmK VNM.Assembly VNM.Type13L

variable {v : Finset (Fin 6) → ℝ} {α β : ℝ} {d e X V Y U : Fin 6}

/-- The total. -/
noncomputable def cZ (v : Finset (Fin 6) → ℝ) (d e V U : Fin 6) : ℝ :=
  (v {d, e, V} + v {d, e, U} - v {V, U}) / 2

def redZ (v : Finset (Fin 6) → ℝ) (c : ℝ) (d e X V Y U : Fin 6) : P :=
  ⟨1 - c, v {X, V}, v {X, Y}, v {X, U}, v {V, Y}, v {V, U}, v {Y, U},
    v {d, e, V} - c, v {d, e, U} - c, v {V, Y, U}, v {X, V, U}⟩

noncomputable def redwZ (v : Finset (Fin 6) → ℝ) (c : ℝ) (X V Y U : Fin 6) :
    Finset (Fin 4) → ℝ :=
  fun P => if P = univ then 1 - c else v (P.image (lab4 X V Y U))

/-- The set `W` of the reduced game: width and `D0` are `max α β`. -/
noncomputable def WZ (v : Finset (Fin 6) → ℝ) (α β : ℝ) (d e X V Y U : Fin 6) :
    Set (Fin 4 → ℝ) :=
  let p := redZ v (cZ v d e V U) d e X V Y U
  Ktext p (Walls3.phi (max α β) (max α β) (alpha p) (beta p)) (alpha p) (beta p)

/-- The hypotheses of Appendix Z, section 2. -/
structure ClassZ (v : Finset (Fin 6) → ℝ) (α β : ℝ) (d e X V Y U : Fin 6) : Prop where
  zero : ∀ i, v {i} = 0
  sa : Superadditive v
  cs : ConstantSum v
  one : v univ = 1
  L : Lab0 d e X V Y U
  xv : v {X, V} ≤ α
  xy : v {X, Y} ≤ α
  xu : v {X, U} ≤ α
  vy : v {V, Y} ≤ α
  vu : v {V, U} ≤ α
  yu : v {Y, U} ≤ α
  dev : v {d, e, V} ≤ β
  deu : v {d, e, U} ≤ β
  r3 : v {X, V, U} ≤ β
  r0 : v {V, Y, U} ≤ β
  dXY : 1 - β ≤ v {d, X, Y}
  dUV : 1 - β ≤ v {d, V, U}
  bal1 : |v {d, e, V} - v {d, e, U}| ≤ v {V, U}
  bal2 : v {V, U} ≤ v {d, e, V} + v {d, e, U}
  b6 : 6 * β ≤ 1
  pos : 0 < max α β
  i1 : 3 * β + 2 * max β (2 * α) + 2 * α < 1
  i2 : 2 * β + max β (2 * α) + α + max α β < 1
  i3 : 2 * β + 2 * max β (2 * α) + max α β < 1

/-- **Appendix Z.** `{x_d = c, x_e = 0} × W` is stable. -/
theorem stableZ (H0 : ClassZ v α β d e X V Y U) :
    IsStable v (S6 d e X V Y U (cZ v d e V U) (cZ v d e V U - cZ v d e V U)
      (WZ v α β d e X V Y U)) := by
  obtain ⟨zero, sa, cs, one, L, xv, xy, xu, vy, vu, yu, dev, deu, r3, r0, dXY, dUV, bal1, bal2,
    b6, Vpos, i1, i2, i3⟩ := H0
  obtain ⟨⟨de, XVn, XYn, XUn, VYn, VUn, YUn⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩⟩ := L
  have L : Lab0 d e X V Y U :=
    ⟨⟨de, XVn, XYn, XUn, VYn, VUn, YUn⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩⟩
  have nn : ∀ a b : Fin 6, a ≠ b → 0 ≤ v {a, b} := fun a b ab => by
    have h := sa {a} {b} (by simpa using ab)
    rw [zero, zero] at h
    have e : ({a} : Finset (Fin 6)) ∪ {b} = {a, b} := rfl
    rw [e] at h
    linarith
  have nxv := nn X V XVn
  have nxy := nn X Y XYn
  have nxu := nn X U XUn
  have nvy := nn V Y VYn
  have nvu := nn V U VUn
  have nyu := nn Y U YUn
  obtain ⟨b1, b2⟩ := abs_le.1 bal1
  set c := cZ v d e V U with hc
  have c0 : 0 ≤ c := by rw [hc]; unfold cZ; linarith
  have cb : c ≤ β := by rw [hc]; unfold cZ; linarith
  set μ := max β (2 * α) with hμ
  set γ := max α β with hγ
  have m1 : β ≤ μ := le_max_left _ _
  have m2 : 2 * α ≤ μ := le_max_right _ _
  have g1 : α ≤ γ := le_max_left _ _
  have g2 : β ≤ γ := le_max_right _ _
  have α0 : 0 ≤ α := nvu.trans vu
  have β0 : 0 ≤ β := by linarith
  have facts : 4 * γ + β ≤ 1 ∧ 3 * γ + 3 * β ≤ 1 := by
    rcases le_total α β with h | h
    · have e : γ = β := max_eq_right h
      exact ⟨by linarith, by linarith⟩
    · have e : γ = α := max_eq_left h
      exact ⟨by linarith, by linarith⟩
  obtain ⟨f4, f3⟩ := facts
  set p := redZ v c d e X V Y U with hp
  have h1e : v {d, e, V} - c = (v {d, e, V} - v {d, e, U} + v {V, U}) / 2 := by
    rw [hc]; unfold cZ; ring
  have h2e : v {d, e, U} - c = (v {d, e, U} - v {d, e, V} + v {V, U}) / 2 := by
    rw [hc]; unfold cZ; ring
  have h1a : 0 ≤ v {d, e, V} - c ∧ v {d, e, V} - c ≤ α := by
    rw [h1e]; exact ⟨by linarith, by linarith⟩
  have h2a : 0 ≤ v {d, e, U} - c ∧ v {d, e, U} - c ≤ α := by
    rw [h2e]; exact ⟨by linarith, by linarith⟩
  have kap : v {V, U} = (v {d, e, V} - c) + (v {d, e, U} - c) := by
    rw [h1e, h2e]; ring
  have G : G0 p γ γ := by
    rw [hp]
    constructor <;> try dsimp only [redZ]
    case h10 => exact h1a.1
    case h20 => exact h2a.1
    case wd0 => exact Vpos
    case gwD => exact le_rfl
    case gwq => linarith
    case g1 => exact kap.le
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
  set φ := Walls3.phi γ γ (alpha p) (beta p) with hφ
  have H : Hyp p γ γ φ (alpha p) (beta p) := ⟨G, kap, phi_ok _ _ _ _ _ G.wd0 G.gwD, or4 _⟩
  have F : Ph γ γ φ (alpha p) (beta p) := ph_phi p G.wd0 G.gwD
  -- complements
  have compl : ∀ A B : Finset (Fin 6), Aᶜ = B → v B = 1 - v A := fun A B h => by
    have := cs A
    rw [h] at this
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
  have cXYU : v {X, Y, U} = 1 - v {d, e, V} := by
    refine compl _ _ (six d e V X Y U (perm _ ?_))
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil]
    ring
  have cXVY : v {X, V, Y} = 1 - v {d, e, U} := by
    refine compl _ _ (six d e U X V Y (perm _ ?_))
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_cons, List.count_nil]
    ring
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
      rw [im _ ne, image_singleton, zero]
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
  have E : WZ v α β d e X V Y U = K p φ (alpha p) (beta p) := by
    exact K_eq_text H
  have st : IsStable w (WZ v α β d e X V Y U) := by
    rw [E]; exact stable W H
  refine VNM.Assembly.stable L zero c0 le_rfl (w := w) im (if_pos rfl) one
    (fun s s0 low => ?_) st (fun z z0 sum und low => ?_)
  · rw [E]
    exact raise W H s0 low
  -- the underpaid step (U2, section 4)
  rw [Fin.sum_univ_four] at sum low
  have zd : z d < c := by
    rcases und with h | h
    · exact h
    · have := z0 e
      linarith
  have ze0 := z0 e
  have zd0 := z0 d
  set y0 : Fin 4 → ℝ := fun j => z (lab4 X V Y U j) with hy0
  have n : ∀ j, 0 ≤ y0 j := fun j => z0 _
  change z d + z e + (y0 0 + y0 1 + y0 2 + y0 3) = 1 at sum
  change 1 - c ≤ y0 0 + y0 1 + y0 2 + y0 3 at low
  have goal : ∃ y ∈ K p φ (alpha p) (beta p), ∃ P : Finset (Fin 4), P.Nonempty ∧
      (∀ j ∈ P, y0 j < y j) ∧ (P = {0, 2} ∧ y 0 + y 2 + c ≤ v {d, X, Y} ∨
        P = {1, 3} ∧ y 1 + y 3 + c ≤ v {d, V, U}) := by
    have n00 := n 0
    have n01 := n 1
    have n02 := n 2
    have n03 := n 3
    have q : p.q = 1 - c := rfl
    have axy : p.axy ≤ α := xy
    have bl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        max (max (p.axu - x) (p.ayu - y)) p.h2 ≤ α ∧ max (max (p.axv - x) (p.avy - y)) p.h1 ≤ α :=
      fun x y x0 y0' =>
        ⟨max_le (max_le (show v {X, U} - x ≤ α by linarith) (show v {Y, U} - y ≤ α by linarith))
          h2a.2, max_le (max_le (show v {X, V} - x ≤ α by linarith)
          (show v {V, Y} - y ≤ α by linarith)) h1a.2⟩
    have two : ∀ (y : Fin 4 → ℝ) (i j : Fin 4), y0 i < y i → y0 j < y j →
        ∀ k ∈ ({i, j} : Finset (Fin 4)), y0 k < y k := fun y i j a b k hk => by
      rcases mem_insert.1 hk with h | h
      · rw [h]; exact a
      · rw [mem_singleton.1 h]; exact b
    by_cases c1 : y0 0 + y0 2 < p.q - μ
    · have aq : p.axy < p.q - μ := by rw [q]; linarith
      set S := (max p.axy (y0 0 + y0 2) + (p.q - μ)) / 2 with hS
      have m : max p.axy (y0 0 + y0 2) < p.q - μ := max_lt aq c1
      have k1 := le_max_left p.axy (y0 0 + y0 2)
      have k2 := le_max_right p.axy (y0 0 + y0 2)
      set t := (S - y0 0 - y0 2) / 2 with ht
      have t0 : 0 < t := by rw [ht, hS]; linarith
      have s2 : y0 0 + t + (y0 2 + t) = S := by rw [ht]; ring
      obtain ⟨a, b⟩ := bl (y0 0 + t) (y0 2 + t) (by linarith) (by linarith)
      obtain ⟨u, _, _, _, mem⟩ := surfAt H (y0 0 + t) (y0 2 + t) _ _ (by linarith) (by linarith)
        (by rw [s2, hS]; linarith) rfl rfl (by rw [hS] at s2; linarith)
      refine ⟨_, mem, {0, 2}, insert_nonempty _ _, two _ 0 2 (show y0 0 < y0 0 + t by linarith)
        (show y0 2 < y0 2 + t by linarith), Or.inl ⟨rfl, ?_⟩⟩
      show y0 0 + t + (y0 2 + t) + c ≤ v {d, X, Y}
      rw [s2, hS]
      linarith
    rw [not_lt] at c1
    have z13 : y0 1 + y0 3 ≤ c + μ := by linarith
    have h1α : p.h1 ≤ α := h1a.2
    have h2α : p.h2 ≤ α := h2a.2
    have h1n : 0 ≤ p.h1 := h1a.1
    have h2n : 0 ≤ p.h2 := h2a.1
    have k12 : p.h1 + p.h2 ≤ α := by
      show v {d, e, V} - c + (v {d, e, U} - c) ≤ α
      rw [← kap]; exact vu
    obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min (min ((1 - 3 * c - 2 * μ - 2 * α) / 4)
        ((1 - 2 * c - μ - α - γ) / 4)) ((1 - 3 * c - 2 * μ + β - γ) / 4) :=
      exists_between (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
    have t1 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_left _ _))
    have t2 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_right _ _))
    have t3 := lt_of_lt_of_le tb (min_le_right _ _)
    set u0 := max (y0 3) p.h2 with hu0
    set v0 := max (y0 1) p.h1 with hv0
    have a1 : y0 3 ≤ u0 := le_max_left _ _
    have a2 : p.h2 ≤ u0 := le_max_right _ _
    have d1 : y0 1 ≤ v0 := le_max_left _ _
    have d2 : p.h1 ≤ v0 := le_max_right _ _
    have uu : u0 ≤ c + μ := max_le (by linarith) (by linarith)
    have vv : v0 ≤ c + μ := max_le (by linarith) (by linarith)
    have uv0 : u0 + v0 ≤ c + μ + α := by
      rcases max_cases (y0 3) p.h2 with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases max_cases (y0 1) p.h1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rw [hu0, hv0, e3, e1] <;> linarith
    set u := max u0 (v0 - γ) + t with hu
    set vv' := max v0 (u0 - γ) + t with hv
    have c3 : u0 + t ≤ u := by rw [hu]; linarith [le_max_left u0 (v0 - γ)]
    have c4 : v0 + t ≤ vv' := by rw [hv]; linarith [le_max_left v0 (u0 - γ)]
    have c5 : u ≤ c + μ + t := by
      have : max u0 (v0 - γ) ≤ c + μ := max_le uu (by linarith)
      rw [hu]; linarith
    have c6 : vv' ≤ c + μ + t := by
      have : max v0 (u0 - γ) ≤ c + μ := max_le vv (by linarith)
      rw [hv]; linarith
    have s13 : u + vv' ≤ max (c + μ + α) (2 * (c + μ) - γ) + 2 * t := by
      have k1 := le_max_left (c + μ + α) (2 * (c + μ) - γ)
      have k2 := le_max_right (c + μ + α) (2 * (c + μ) - γ)
      rcases max_cases u0 (v0 - γ) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases max_cases v0 (u0 - γ) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rw [hu, hv, e3, e1] <;> linarith
    have big : max (c + μ + α) (2 * (c + μ) - γ) + 2 * t < 1 - c - γ := by
      have : max (c + μ + α) (2 * (c + μ) - γ) < 1 - c - γ - 2 * t :=
        max_lt (by linarith) (by linarith)
      linarith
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
    have xα : α ≤ x := by rw [hx, q]; linarith
    have yα : α ≤ y := by rw [hy, q]; linarith
    have l : max (max (p.axu - x) (p.ayu - y)) p.h2 = p.h2 :=
      max_eq_right (max_le (show v {X, U} - x ≤ v {d, e, U} - c by linarith [h2a.1])
        (show v {Y, U} - y ≤ v {d, e, U} - c by linarith [h2a.1]))
    have m : max (max (p.axv - x) (p.avy - y)) p.h1 = p.h1 :=
      max_eq_right (max_le (show v {X, V} - x ≤ v {d, e, V} - c by linarith [h1a.1])
        (show v {V, Y} - y ≤ v {d, e, V} - c by linarith [h1a.1]))
    have R : p.q - x - y = u + vv' := by rw [hx, hy]; ring
    have D : x - y = u - vv' := by rw [hx, hy]; ring
    have xy' : p.axy ≤ x + y := by
      have : p.q - x - y ≤ 1 - c - γ := by rw [R]; linarith
      rw [q] at this
      linarith
    obtain ⟨ee, he, _, _, mem⟩ := surfAt H x y _ _ (by linarith) (by linarith) xy' l.symm m.symm
      (by rw [R]; linarith)
    have eu : ee = u := by
      have ph : φ (u - vv') = u - vv' := by
        rw [F.mid _ (by linarith) (by linarith), clip, min_eq_left e1, max_eq_right e2]
      have half : (u + vv' + (u - vv')) / 2 = u := by ring
      rw [he, R, D, ph, half, min_eq_left (by linarith), max_eq_right (by linarith)]
    have ev : p.q - x - y - ee = vv' := by rw [eu, R]; ring
    rw [ev, eu] at mem
    refine ⟨_, mem, {1, 3}, insert_nonempty _ _, two _ 1 3 (show y0 1 < vv' by linarith)
      (show y0 3 < u by linarith), Or.inr ⟨rfl, ?_⟩⟩
    show vv' + u + c ≤ v {d, V, U}
    linarith
  obtain ⟨y, hy, P, ne, lt, h⟩ := goal
  refine ⟨y, by rw [E]; exact hy, P, ne, lt, Or.inr (Or.inl ⟨zd, ?_⟩)⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [sum_pair (by decide), image_insert, image_singleton, l0, l2]; exact h
  · rw [sum_pair (by decide), image_insert, image_singleton, l1, l3]; exact h

/-- The degenerate case `α = β = 0` is covered by larger bounds. -/
theorem solvableZ (zero : ∀ i, v {i} = 0) (sa : Superadditive v) (cs : ConstantSum v)
    (one : v univ = 1) (L : Lab0 d e X V Y U)
    (pairs : v {X, V} ≤ α ∧ v {X, Y} ≤ α ∧ v {X, U} ≤ α ∧ v {V, Y} ≤ α ∧ v {V, U} ≤ α ∧
      v {Y, U} ≤ α)
    (weak : v {d, e, V} ≤ β ∧ v {d, e, U} ≤ β ∧ v {X, V, U} ≤ β ∧ v {V, Y, U} ≤ β)
    (strong : 1 - β ≤ v {d, X, Y} ∧ 1 - β ≤ v {d, V, U})
    (bal : |v {d, e, V} - v {d, e, U}| ≤ v {V, U} ∧ v {V, U} ≤ v {d, e, V} + v {d, e, U})
    (b6 : 6 * β ≤ 1) (i1 : 3 * β + 2 * max β (2 * α) + 2 * α < 1)
    (i2 : 2 * β + max β (2 * α) + α + max α β < 1)
    (i3 : 2 * β + 2 * max β (2 * α) + max α β < 1) : Solvable v := by
  obtain ⟨xv, xy, xu, vy, vu, yu⟩ := pairs
  obtain ⟨dev, deu, r3, r0⟩ := weak
  obtain ⟨dXY, dUV⟩ := strong
  obtain ⟨bal1, bal2⟩ := bal
  by_cases h : 0 < max α β
  · exact ⟨_, stableZ (α := α) (β := β) ⟨zero, sa, cs, one, L, xv, xy, xu, vy, vu, yu, dev, deu,
      r3, r0, dXY, dUV, bal1, bal2, b6, h, i1, i2, i3⟩⟩
  rw [not_lt] at h
  have a0 : α ≤ 0 := (le_max_left _ _).trans h
  have b0 : β ≤ 0 := (le_max_right _ _).trans h
  have h1 : max (1 / 100 : ℝ) (2 * 0) = 1 / 100 := by norm_num
  have h2 : max (0 : ℝ) (1 / 100) = 1 / 100 := by norm_num
  exact ⟨_, stableZ (α := 0) (β := 1 / 100) ⟨zero, sa, cs, one, L, xv.trans a0, xy.trans a0,
    xu.trans a0, vy.trans a0, vu.trans a0, yu.trans a0, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, bal1, bal2, by norm_num, by rw [h2]; norm_num,
    by rw [h1]; norm_num, by rw [h1, h2]; norm_num, by rw [h1, h2]; norm_num⟩⟩

/-- **The simple form**: `α ≤ 1/12`, `β < 1/6`, `α ≤ β/2`. -/
theorem solvableZ_simple (zero : ∀ i, v {i} = 0) (sa : Superadditive v) (cs : ConstantSum v)
    (one : v univ = 1) (L : Lab0 d e X V Y U) (a12 : α ≤ 1 / 12) (b16 : β < 1 / 6)
    (ab : α ≤ β / 2)
    (pairs : v {X, V} ≤ α ∧ v {X, Y} ≤ α ∧ v {X, U} ≤ α ∧ v {V, Y} ≤ α ∧ v {V, U} ≤ α ∧
      v {Y, U} ≤ α)
    (weak : v {d, e, V} ≤ β ∧ v {d, e, U} ≤ β ∧ v {X, V, U} ≤ β ∧ v {V, Y, U} ≤ β)
    (strong : 1 - β ≤ v {d, X, Y} ∧ 1 - β ≤ v {d, V, U})
    (bal : |v {d, e, V} - v {d, e, U}| ≤ v {V, U} ∧ v {V, U} ≤ v {d, e, V} + v {d, e, U}) :
    Solvable v := by
  have α0 : 0 ≤ α := by
    have h := sa {V} {U} (by simpa using L.ne.2.2.2.2.2.1)
    rw [zero, zero] at h
    have e : ({V} : Finset (Fin 6)) ∪ {U} = {V, U} := rfl
    rw [e] at h
    linarith [pairs.2.2.2.2.1]
  have m : max β (2 * α) = β := max_eq_left (by linarith)
  have n : max α β = β := max_eq_right (by linarith)
  refine solvableZ (α := α) (β := β) zero sa cs one L pairs weak strong bal (by linarith) ?_ ?_ ?_
  · rw [m]; linarith
  · rw [m, n]; linarith
  · rw [m, n]; linarith

/-! ## A member that is not near-equal (`d, e, X, V, Y, U = 0, …, 5`; worths in hundredths) -/

def pz (S : Finset (Fin 6)) : ℕ :=
  if S = {2, 3} then 1 else if S = {2, 4} then 2 else if S = {2, 5} then 3
  else if S = {3, 4} then 4 else if S = {3, 5} then 6 else if S = {4, 5} then 8 else 10

/-- The weak triple of each complementary pair. -/
def weakZ : List (Finset (Fin 6) × ℕ) :=
  [({0, 1, 3}, 12), ({0, 1, 5}, 14), ({2, 3, 5}, 13), ({3, 4, 5}, 15), ({1, 3, 5}, 12),
    ({1, 2, 4}, 12), ({0, 2, 3}, 12), ({0, 2, 5}, 12), ({0, 3, 4}, 12), ({0, 4, 5}, 12)]

def t3 (S : Finset (Fin 6)) : ℕ :=
  match weakZ.find? (fun x => x.1 = S), weakZ.find? (fun x => x.1 = Sᶜ) with
  | some x, _ => x.2
  | none, some y => 100 - y.2
  | none, none => 0

def tz (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then pz S
  else if S.card = 3 then t3 S
  else if S.card = 4 then 100 - pz Sᶜ
  else 100

noncomputable def memberZ : Finset (Fin 6) → ℝ := fun S => (tz S : ℝ) / 100

set_option maxRecDepth 100000 in
lemma tz_cs : ∀ S : Finset (Fin 6), tz S + tz Sᶜ = 100 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tz_sa : ∀ S T : Finset (Fin 6), Disjoint S T → tz S + tz T ≤ tz (S ∪ T) := by decide

theorem memberZ_solvable : Solvable memberZ := by
  have ev : ∀ (S : Finset (Fin 6)) (n : ℕ), tz S = n → memberZ S = (n : ℝ) / 100 :=
    fun S n h => by rw [memberZ, h]
  have zero : ∀ i : Fin 6, memberZ {i} = 0 := fun i => by
    rw [ev {i} 0 (by revert i; decide)]; norm_num
  have sa : Superadditive memberZ := fun S T h => by
    have := tz_sa S T h
    have c : (tz S : ℝ) + tz T ≤ tz (S ∪ T) := by exact_mod_cast this
    unfold memberZ
    linarith
  have one : memberZ univ = 1 := by
    rw [ev univ 100 (by decide)]; norm_num
  have cs : ConstantSum memberZ := fun S => by
    have c : (tz S : ℝ) + tz Sᶜ = 100 := by exact_mod_cast tz_cs S
    rw [one]
    unfold memberZ
    linarith
  have L : Lab0 (0 : Fin 6) 1 2 3 4 5 := ⟨by decide, by decide⟩
  refine solvableZ_simple (α := 8 / 100) (β := 16 / 100) zero sa cs one L (by norm_num)
    (by norm_num) (by norm_num) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [ev {2, 3} 1 (by decide)]; norm_num
  · rw [ev {2, 4} 2 (by decide)]; norm_num
  · rw [ev {2, 5} 3 (by decide)]; norm_num
  · rw [ev {3, 4} 4 (by decide)]; norm_num
  · rw [ev {3, 5} 6 (by decide)]; norm_num
  · rw [ev {4, 5} 8 (by decide)]; norm_num
  · rw [ev {0, 1, 3} 12 (by decide)]; norm_num
  · rw [ev {0, 1, 5} 14 (by decide)]; norm_num
  · rw [ev {2, 3, 5} 13 (by decide)]; norm_num
  · rw [ev {3, 4, 5} 15 (by decide)]; norm_num
  · rw [ev {0, 2, 4} 88 (by decide)]; norm_num
  · rw [ev {0, 3, 5} 88 (by decide)]; norm_num
  · rw [ev {0, 1, 3} 12 (by decide), ev {0, 1, 5} 14 (by decide), ev {3, 5} 6 (by decide)]
    rw [abs_le]; norm_num
  · rw [ev {0, 1, 3} 12 (by decide), ev {0, 1, 5} 14 (by decide), ev {3, 5} 6 (by decide)]
    norm_num

/-- The member is not near-equal: two of its pairs are `0.01` and `0.10`. -/
theorem memberZ_far (a ε : ℝ) (ε30 : ε ≤ a / 30) (h1 : |memberZ {2, 3} - a| ≤ ε)
    (h2 : |memberZ {0, 1} - a| ≤ ε) : False := by
  have e1 : memberZ {2, 3} = 1 / 100 := by
    rw [memberZ, show tz {2, 3} = 1 by decide]; norm_num
  have e2 : memberZ {0, 1} = 10 / 100 := by
    rw [memberZ, show tz {0, 1} = 10 by decide]; norm_num
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  linarith

end VNM.ClassZ

#print axioms VNM.ClassZ.stableZ
#print axioms VNM.ClassZ.solvableZ_simple
#print axioms VNM.ClassZ.memberZ_solvable
#print axioms VNM.ClassZ.memberZ_far
