import Walls3

/-!
Theorem K, the reduced four-player part, `T = (X, v, Y, u) = (0, 1, 2, 3)`.
Hypotheses: `G0 p D0 wd` (the explicit inequalities), `kappa = 0` (`avu = h1 + h2`),
`Or4 p α β` (the signs) and `Phi p D0 wd φ α β` (the surface function).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.ThmK

open VNM.Shape VNM.Walls VNM.Walls3

variable {p : P} {D0 wd : ℝ} {φ : ℝ → ℝ} {α β : Bool} {w : Finset (Fin 4) → ℝ}

def VY (p : P) : Prop := 0 < E3 p ∧ 0 < E4 p
def VX (p : P) : Prop := 0 < E1 p ∧ 0 < E2 p

/-- `x_v = h1`, `x_u = h2`: the core and the walls of both sides. -/
def Mid (p : P) (x : Fin 4 → ℝ) : Prop := x 1 = p.h1 ∧ x 3 = p.h2

def CutU (p : P) (α β : Bool) (x : Fin 4 → ℝ) : Prop :=
  x 1 + x 3 = p.avu ∧ p.h2 ≤ x 3 ∧ (α = true → VY p → p.r3 - p.h1 ≤ x 0 + x 3) ∧
    (β = true → VX p → p.r0 - p.h1 ≤ x 2 + x 3)

def CutV (p : P) (α β : Bool) (x : Fin 4 → ℝ) : Prop :=
  x 1 + x 3 = p.avu ∧ p.h1 ≤ x 1 ∧ (α = false → VY p → p.r3 - p.h2 ≤ x 0 + x 1) ∧
    (β = false → VX p → p.r0 - p.h2 ≤ x 2 + x 1)

def Low (p : P) (α β : Bool) (x : Fin 4 → ℝ) : Prop :=
  Mid p x ∨ CutU p α β x ∨ CutV p α β x ∨ SlXu p x ∨ SlXv p x ∨ SlYu p x ∨ SlYv p x

/-- The set. -/
def K (p : P) (φ : ℝ → ℝ) (α β : Bool) : Set (Fin 4 → ℝ) :=
  {x | Pay p x ∧ (Surf2 p φ x ∨ (Pairs p x ∧ Low p α β x))}

structure Hyp (p : P) (D0 wd : ℝ) (φ : ℝ → ℝ) (α β : Bool) : Prop where
  g : G0 p D0 wd
  kap : p.avu = p.h1 + p.h2
  f : Phi p D0 wd φ α β
  o : Or4 p α β

lemma Hyp.uv (H : Hyp p D0 wd φ α β) : Hyp (suv p) D0 wd (fun t => -φ t) (!α) (!β) :=
  ⟨H.g.uv, show p.avu = p.h2 + p.h1 by rw [H.kap, add_comm], H.f.uv, H.o.uv⟩

lemma Hyp.xy (H : Hyp p D0 wd φ α β) : Hyp (sxy p) D0 wd (fun t => φ (-t)) β α :=
  ⟨H.g.xy, H.kap, H.f.xy, H.o.xy⟩

lemma pairs (H : Hyp p D0 wd φ α β) {x : Fin 4 → ℝ} (hx : x ∈ K p φ α β) : Pairs p x := by
  obtain ⟨pay, c | c⟩ := hx
  · have b := surf2_bounds pay c
    have u := lu_ge (p := p) x
    have v := lv_ge (p := p) x
    exact ⟨by linarith, c.1, by linarith, by linarith, by linarith [H.kap], by linarith⟩
  · exact c.1

/-! ## The two exchanges -/

lemma surf_uv {x : Fin 4 → ℝ} (pay : Pay p x) (c : Surf2 p φ x) :
    Surf2 (suv p) (fun t => -φ t) (x ∘ τ) := by
  obtain ⟨c1, c2, c3⟩ := c
  have tot := pay.2
  refine ⟨c1, ?_, ?_⟩
  · show lv p x + lu p x ≤ p.q - x 0 - x 2
    linarith
  · show x 1 = max (lv p x) (min ((p.q - x 0 - x 2 + -φ (x 0 - x 2)) / 2)
      (p.q - x 0 - x 2 - lu p x))
    have h1 : x 1 = (p.q - x 0 - x 2) - x 3 := by linarith
    rw [c3, flip_clip c2] at h1
    rw [h1]
    congr 2
    ring

lemma K_uv {x : Fin 4 → ℝ} (hx : x ∈ K p φ α β) :
    (x ∘ τ) ∈ K (suv p) (fun t => -φ t) (!α) (!β) := by
  obtain ⟨pay, c⟩ := hx
  have e0 : (x ∘ τ) 0 = x 0 := rfl
  have e1 : (x ∘ τ) 1 = x 3 := rfl
  have e2 : (x ∘ τ) 2 = x 2 := rfl
  have e3 : (x ∘ τ) 3 = x 1 := rfl
  have tot := pay.2
  have prs : Pairs p x → Pairs (suv p) (x ∘ τ) := by
    rintro ⟨q1, q2, q3, q4, q5, q6⟩
    unfold Pairs suv
    simp only [e0, e1, e2, e3]
    exact ⟨q3, q2, q1, by linarith, by linarith, by linarith⟩
  refine ⟨⟨fun i => pay.1 _, by rw [e0, e1, e2, e3]; show _ = p.q; linarith⟩, ?_⟩
  rcases c with c | ⟨q, c⟩
  · exact Or.inl (surf_uv pay c)
  refine Or.inr ⟨prs q, ?_⟩
  rcases c with c | c | c | c | c | c | c
  · exact Or.inl ⟨c.2, c.1⟩
  · obtain ⟨s, h, a, b⟩ := c
    refine Or.inr (Or.inr (Or.inl ⟨show x 3 + x 1 = p.avu by linarith, h, ?_, ?_⟩))
    · intro na v
      exact a (by simpa using na) ⟨v.2, v.1⟩
    · intro nb v
      exact b (by simpa using nb) ⟨v.2, v.1⟩
  · obtain ⟨s, h, a, b⟩ := c
    refine Or.inr (Or.inl ⟨show x 3 + x 1 = p.avu by linarith, h, ?_, ?_⟩)
    · intro na v
      exact a (by simpa using na) ⟨v.2, v.1⟩
    · intro nb v
      exact b (by simpa using nb) ⟨v.2, v.1⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))

lemma K_xy {x : Fin 4 → ℝ} (hx : x ∈ K p φ α β) :
    (x ∘ ρ) ∈ K (sxy p) (fun t => φ (-t)) β α := by
  obtain ⟨pay, c⟩ := hx
  have e0 : (x ∘ ρ) 0 = x 2 := rfl
  have e1 : (x ∘ ρ) 1 = x 1 := rfl
  have e2 : (x ∘ ρ) 2 = x 0 := rfl
  have e3 : (x ∘ ρ) 3 = x 3 := rfl
  have tot := pay.2
  have prs : Pairs p x → Pairs (sxy p) (x ∘ ρ) := by
    rintro ⟨q1, q2, q3, q4, q5, q6⟩
    unfold Pairs sxy
    simp only [e0, e1, e2, e3]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨⟨fun i => pay.1 _, by rw [e0, e1, e2, e3]; show _ = p.q; linarith⟩, ?_⟩
  rcases c with c | ⟨q, c⟩
  · obtain ⟨c1, c2, c3⟩ := c
    have elu : lu (sxy p) (x ∘ ρ) = lu p x := by
      unfold lu sxy; simp only [e0, e2]; rw [max_comm (p.ayu - x 2)]
    have elv : lv (sxy p) (x ∘ ρ) = lv p x := by
      unfold lv sxy; simp only [e0, e2]; rw [max_comm (p.avy - x 2)]
    have R : (sxy p).q - (x ∘ ρ) 0 - (x ∘ ρ) 2 = p.q - x 0 - x 2 := by
      rw [e0, e2]; show p.q - x 2 - x 0 = _; ring
    refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [e0, e2]; show p.axy ≤ _; linarith
    · rw [elu, elv, R]; exact c2
    · rw [elu, elv, R, e3]
      have d : -((x ∘ ρ) 0 - (x ∘ ρ) 2) = x 0 - x 2 := by rw [e0, e2]; ring
      show x 3 = max (lu p x) (min ((p.q - x 0 - x 2 + φ (-((x ∘ ρ) 0 - (x ∘ ρ) 2))) / 2)
        (p.q - x 0 - x 2 - lv p x))
      rw [d]; exact c3
  refine Or.inr ⟨prs q, ?_⟩
  rcases c with c | c | c | c | c | c | c
  · exact Or.inl c
  · obtain ⟨s, h, a, b⟩ := c
    exact Or.inr (Or.inl ⟨s, h, fun x v => b x v, fun x v => a x v⟩)
  · obtain ⟨s, h, a, b⟩ := c
    exact Or.inr (Or.inr (Or.inl ⟨s, h, fun x v => b x v, fun x v => a x v⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))

lemma game_uv (W : Game p w) : Game (suv p) (fun S => w (S.image τ)) := by
  have im : ∀ S T : Finset (Fin 4), S.image τ = T → w (S.image τ) = w T :=
    fun S T e => by rw [e]
  constructor
  case single =>
    intro i
    show w _ = 0
    rw [im {i} {τ i} (image_singleton _ _)]; exact W.single _
  case all => rw [im univ univ (by decide)]; exact W.all
  case xv => rw [im {0, 1} {0, 3} (by decide)]; exact W.xu
  case xy => rw [im {0, 2} {0, 2} (by decide)]; exact W.xy
  case xu => rw [im {0, 3} {0, 1} (by decide)]; exact W.xv
  case vy => rw [im {1, 2} {2, 3} (by decide)]; exact W.yu
  case vu => rw [im {1, 3} {1, 3} (by decide)]; exact W.vu
  case yu => rw [im {2, 3} {1, 2} (by decide)]; exact W.vy
  case tu => rw [im {0, 1, 2} {0, 2, 3} (by decide)]; exact W.tv
  case tv => rw [im {0, 2, 3} {0, 1, 2} (by decide)]; exact W.tu
  case tx => rw [im {1, 2, 3} {1, 2, 3} (by decide)]; exact W.tx
  case ty => rw [im {0, 1, 3} {0, 1, 3} (by decide)]; exact W.ty

lemma game_xy (W : Game p w) : Game (sxy p) (fun S => w (S.image ρ)) := by
  have im : ∀ S T : Finset (Fin 4), S.image ρ = T → w (S.image ρ) = w T :=
    fun S T e => by rw [e]
  constructor
  case single =>
    intro i
    show w _ = 0
    rw [im {i} {ρ i} (image_singleton _ _)]; exact W.single _
  case all => rw [im univ univ (by decide)]; exact W.all
  case xv => rw [im {0, 1} {1, 2} (by decide)]; exact W.vy
  case xy => rw [im {0, 2} {0, 2} (by decide)]; exact W.xy
  case xu => rw [im {0, 3} {2, 3} (by decide)]; exact W.yu
  case vy => rw [im {1, 2} {0, 1} (by decide)]; exact W.xv
  case vu => rw [im {1, 3} {1, 3} (by decide)]; exact W.vu
  case yu => rw [im {2, 3} {0, 3} (by decide)]; exact W.xu
  case tu => rw [im {0, 1, 2} {0, 1, 2} (by decide)]; exact W.tu
  case tv => rw [im {0, 2, 3} {0, 2, 3} (by decide)]; exact W.tv
  case tx => rw [im {1, 2, 3} {0, 1, 3} (by decide)]; exact W.ty
  case ty => rw [im {0, 1, 3} {1, 2, 3} (by decide)]; exact W.tx

lemma dom_swap {σ : Fin 4 → Fin 4} (σσ : ∀ i, σ (σ i) = i) {y z : Fin 4 → ℝ}
    (h : Dominates (fun S => w (S.image σ)) y (z ∘ σ)) : Dominates w (y ∘ σ) z := by
  obtain ⟨S, ne, le, lt⟩ := h
  refine ⟨S.image σ, ne.image _, ?_, fun i hi => ?_⟩
  · have inj : Set.InjOn σ S := fun a _ b _ e => by
      have := congrArg σ e
      rwa [σσ, σσ] at this
    rw [sum_image inj]
    simp only [Function.comp, σσ]
    exact le
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    have := lt j hj
    show z (σ j) < y (σ (σ j))
    rw [σσ]; exact this

/-! ## In the set or dominated -/

def Cl (p : P) (φ : ℝ → ℝ) (α β : Bool) (w : Finset (Fin 4) → ℝ) (z : Fin 4 → ℝ) : Prop :=
  z ∈ K p φ α β ∨ ∃ y ∈ K p φ α β, Dominates w y z

lemma Cl_uv {z : Fin 4 → ℝ}
    (h : Cl (suv p) (fun t => -φ t) (!α) (!β) (fun S => w (S.image τ)) (z ∘ τ)) :
    Cl p φ α β w z := by
  have back : ∀ y : Fin 4 → ℝ, y ∈ K (suv p) (fun t => -φ t) (!α) (!β) → (y ∘ τ) ∈ K p φ α β := by
    intro y hy
    have := K_uv hy
    simp only [neg_neg, Bool.not_not] at this
    exact this
  rcases h with m | ⟨y, hy, d⟩
  · have := back _ m
    rw [ττ] at this
    exact Or.inl this
  · exact Or.inr ⟨y ∘ τ, back y hy, dom_swap (by decide) d⟩

lemma Cl_xy {z : Fin 4 → ℝ}
    (h : Cl (sxy p) (fun t => φ (-t)) β α (fun S => w (S.image ρ)) (z ∘ ρ)) :
    Cl p φ α β w z := by
  have back : ∀ y : Fin 4 → ℝ, y ∈ K (sxy p) (fun t => φ (-t)) β α → (y ∘ ρ) ∈ K p φ α β := by
    intro y hy
    have := K_xy hy
    simp only [neg_neg] at this
    exact this
  rcases h with m | ⟨y, hy, d⟩
  · have := back _ m
    rw [ρρ] at this
    exact Or.inl this
  · exact Or.inr ⟨y ∘ ρ, back y hy, dom_swap (by decide) d⟩

lemma by2 {y z : Fin 4 → ℝ} (hy : y ∈ K p φ α β) (i j : Fin 4) (ij : i ≠ j) (a : z i < y i)
    (b : z j < y j) (le : y i + y j ≤ w {i, j}) : Cl p φ α β w z := by
  refine Or.inr ⟨y, hy, {i, j}, insert_nonempty _ _, by rw [sum_pair ij]; exact le,
    fun k hk => ?_⟩
  rcases mem_insert.1 hk with h | h
  · rw [h]; exact a
  · rw [mem_singleton.1 h]; exact b

lemma by3 {y z : Fin 4 → ℝ} (hy : y ∈ K p φ α β) (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (a : z i < y i) (b : z j < y j) (c : z k < y k)
    (le : y i + y j + y k ≤ w {i, j, k}) : Cl p φ α β w z := by
  refine Or.inr ⟨y, hy, {i, j, k}, insert_nonempty _ _,
    by rw [sum_insert (by simp [ij, ik]), sum_pair jk, ← add_assoc]; exact le, fun l hl => ?_⟩
  rcases mem_insert.1 hl with h | h
  · rw [h]; exact a
  rcases mem_insert.1 h with h | h
  · rw [h]; exact b
  · rw [mem_singleton.1 h]; exact c

/-! ## Points of the set -/

lemma low_mem {x : Fin 4 → ℝ} (pay : Pay p x) (pr : Pairs p x) (l : Low p α β x) :
    x ∈ K p φ α β := ⟨pay, Or.inr ⟨pr, l⟩⟩

/-- The surface over `(X, Y)`. -/
lemma surfAt (H : Hyp p D0 wd φ α β) (X Y L M : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (xy : p.axy ≤ X + Y)
    (hL : L = max (max (p.axu - X) (p.ayu - Y)) p.h2)
    (hM : M = max (max (p.axv - X) (p.avy - Y)) p.h1) (room : L + M ≤ p.q - X - Y) :
    ∃ u, u = max L (min ((p.q - X - Y + φ (X - Y)) / 2) (p.q - X - Y - M)) ∧ L ≤ u ∧
      u ≤ p.q - X - Y - M ∧ ![X, p.q - X - Y - u, Y, u] ∈ K p φ α β := by
  set u := max L (min ((p.q - X - Y + φ (X - Y)) / 2) (p.q - X - Y - M)) with hu
  have a : L ≤ u := le_max_left _ _
  have b : u ≤ p.q - X - Y - M := max_le (by linarith) (min_le_right _ _)
  have L0 : 0 ≤ L := hL ▸ H.g.h20.trans (le_max_right _ _)
  have M0 : 0 ≤ M := hM ▸ H.g.h10.trans (le_max_right _ _)
  have l : lu p ![X, p.q - X - Y - u, Y, u] = L := hL.symm
  have m : lv p ![X, p.q - X - Y - u, Y, u] = M := hM.symm
  have R : p.q - (![X, p.q - X - Y - u, Y, u] : Fin 4 → ℝ) 0 -
      (![X, p.q - X - Y - u, Y, u] : Fin 4 → ℝ) 2 = p.q - X - Y := rfl
  refine ⟨u, rfl, a, b, mk_pay _ _ _ _ X0 (by linarith) Y0 (by linarith) (by ring),
    Or.inl ⟨xy, ?_, ?_⟩⟩
  · rw [l, m, R]; exact room
  · rw [l, m, R]; exact hu

/-- A surface point with `v` and `u` at their floors. -/
lemma surfFloor (H : Hyp p D0 wd φ α β) (X Y u v : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (xy : p.axy ≤ X + Y) (eu : u = max (max (p.axu - X) (p.ayu - Y)) p.h2)
    (ev : v = max (max (p.axv - X) (p.avy - Y)) p.h1) (s : X + v + Y + u = p.q) :
    ![X, v, Y, u] ∈ K p φ α β := by
  obtain ⟨e, he, l, r, m⟩ := surfAt H X Y u v X0 Y0 xy eu ev (by linarith)
  have eq : e = u := by
    refine le_antisymm (by linarith) l
  have ev' : p.q - X - Y - u = v := by linarith
  rwa [eq, ev'] at m

/-- A surface point over the `Y`-cap with `v = h1` (orientation `alpha = +1`). -/
lemma capV (H : Hyp p D0 wd φ true β) (X Y u : ℝ) (X0 : 0 ≤ X) (cap' : p.q - p.r3 ≤ Y)
    (hu : p.h2 ≤ u) (xu : p.axu ≤ X + u) (xv : p.axv ≤ X + p.h1) (s : X + p.h1 + Y + u = p.q) :
    ![X, p.h1, Y, u] ∈ K p φ true β := by
  obtain ⟨q0, f0, f3⟩ := H.g.facts
  have om0 := H.g.wd0
  have Y0 : 0 ≤ Y := by linarith
  have u0 : 0 ≤ u := H.g.h20.trans hu
  have pay := mk_pay (p := p) X p.h1 Y u X0 H.g.h10 Y0 u0 s
  have l : lu p ![X, p.h1, Y, u] ≤ u := by
    show max (max (p.axu - X) (p.ayu - Y)) p.h2 ≤ u
    exact max_le (max_le (by linarith) (by linarith [H.g.g3f])) hu
  have m : lv p ![X, p.h1, Y, u] = p.h1 := by
    show max (max (p.axv - X) (p.avy - Y)) p.h1 = p.h1
    exact max_eq_right (max_le (by linarith) (by linarith [H.g.g3d, H.g.h10]))
  have R : p.q - (![X, p.h1, Y, u] : Fin 4 → ℝ) 0 - (![X, p.h1, Y, u] : Fin 4 → ℝ) 2 =
      p.h1 + u := by
    show p.q - X - Y = p.h1 + u; linarith
  have phi := cap H.g H.f pay (show p.q - p.r3 ≤ Y from cap')
  refine ⟨pay, Or.inl ⟨?_, ?_, ?_⟩⟩
  · show p.axy ≤ X + Y
    linarith [H.g.g3b]
  · rw [m, R]; linarith
  · rw [m, R, phi]
    show u = _
    simp only [if_true]
    have e : p.h1 + u - p.h1 = u := by ring
    rw [e, min_eq_right (by linarith [H.g.g5c]), max_eq_right l]

/-! ## Internal stability -/

/-- Coalition `XvY`: nothing dominates through it. -/
lemma noU (H : Hyp p D0 wd φ α β) {x y : Fin 4 → ℝ} (hx : x ∈ K p φ α β) (hy : y ∈ K p φ α β)
    (h3 : p.h2 ≤ x 3) (a : y 0 < x 0) (b : y 1 < x 1) (c : y 2 < x 2) : False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs H hy
  have tx := hx.1.2
  have ty := hy.1.2
  have k := H.kap
  have h3' : x 3 < y 3 := by linarith
  have ys : Surf2 p φ y := by
    rcases hy.2 with s | ⟨_, l⟩
    · exact s
    rcases l with m | ⟨s, _⟩ | ⟨s, _⟩ | s | s | s | s
    · have := m.2; linarith
    · linarith
    · linarith
    · have := s.2.2.1; linarith
    · have := s.2.2.2.2.2; linarith
    · have := s.2.2.1; linarith
    · have := s.2.2.2.2.2; linarith
  have yv := surf2_bounds hy.1 ys
  have y1 : p.h1 ≤ y 1 := (lv_ge (p := p) y).2.2.trans yv.2
  have xs : Surf2 p φ x := by
    rcases hx.2 with s | ⟨_, l⟩
    · exact s
    rcases l with m | ⟨s, _⟩ | ⟨s, hh, _⟩ | s | s | s | s
    · have := m.1; linarith
    · linarith
    · linarith
    · have := s.2.2.2.2.2; linarith
    · have := s.2.2.1; linarith
    · have := s.2.2.2.2.2; linarith
    · have := s.2.2.1; linarith
  have := surf_mono H.f hx.1 hy.1 xs ys a.le c.le
  linarith

/-- Coalition `Xvu` with `alpha = +1`. -/
lemma noYp (H : Hyp p D0 wd φ true β) {x y : Fin 4 → ℝ} (hx : x ∈ K p φ true β)
    (hy : y ∈ K p φ true β) (s3 : x 0 + x 1 + x 3 ≤ p.r3) (a : y 0 < x 0) (b : y 1 < x 1)
    (c : y 3 < x 3) : False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs H hy
  obtain ⟨q0, f0, f3⟩ := H.g.facts
  have tx := hx.1.2
  have ty := hy.1.2
  have k := H.kap
  have om0 := H.g.wd0
  have h2c : x 2 < y 2 := by linarith
  have X2 : p.q - p.r3 ≤ x 2 := by linarith
  have h10 := H.g.h10
  have h20 := H.g.h20
  -- `x` is on the surface, with `v = h1`
  have xs : Surf2 p φ x := by
    rcases hx.2 with s | ⟨_, l⟩
    · exact s
    rcases l with m | ⟨s, _⟩ | ⟨s, _⟩ | s | s | s | s
    · have := m.1; have := m.2; linarith
    · linarith
    · linarith
    · have := s.2.2.1; linarith
    · have := s.2.2.1; linarith
    · have := s.2.1; linarith [H.g.g3f, H.g.g3h]
    · have := s.2.1; linarith [H.g.g3d, H.g.g3g]
  have xv : x 1 = p.h1 := by
    have phi := cap H.g H.f hx.1 X2
    obtain ⟨c1, c2, c3⟩ := xs
    have R : p.q - x 0 - x 2 ≤ p.r3 := by linarith [hx.1.1 0]
    have m : lv p x = max (p.axv - x 0) p.h1 := by
      unfold lv
      have : p.avy - x 2 ≤ p.h1 := by linarith [H.g.g3d]
      rw [max_assoc, max_eq_right this]
    have mv := (lv_ge (p := p) x).2.2
    have big : p.q - x 0 - x 2 - lv p x ≤ (p.q - x 0 - x 2 + φ (x 0 - x 2)) / 2 := by
      rw [phi]; simp only [if_true]; linarith [H.g.g5c]
    rw [min_eq_right big, max_eq_right (by linarith)] at c3
    have e : x 1 = lv p x := by linarith
    rcases max_cases (p.axv - x 0) p.h1 with ⟨e1, _⟩ | ⟨e1, _⟩
    · linarith
    · linarith
  -- so `y` is in the upper strip
  have y1 : y 1 < p.h1 := xv ▸ b
  have ys : CutU p true β y := by
    rcases hy.2 with s | ⟨_, l⟩
    · have := surf2_bounds hy.1 s
      linarith [(lv_ge (p := p) y).2.2]
    rcases l with m | s | ⟨_, h, _⟩ | s | s | s | s
    · have := m.1; linarith
    · exact s
    · linarith
    · obtain ⟨s1, s2, s3', s4, s5, s6⟩ := s
      have e3 : 0 < E3 p := by unfold E3; linarith
      have o := H.o.b rfl e3
      unfold E3 E4 at o
      linarith
    · have := s.2.1; linarith
    · have := s.2.1; linarith [H.g.g3f, H.g.g3h]
    · have := s.2.1; linarith [H.g.g3d, H.g.g3g]
  obtain ⟨s, h, cu, _⟩ := ys
  by_cases e3 : E3 p ≤ 0
  · unfold E3 at e3
    linarith
  rw [not_le] at e3
  have e4 : 0 < E4 p := lt_of_lt_of_le e3 (H.o.b rfl e3)
  have := cu rfl ⟨e3, e4⟩
  linarith

lemma noY (H : Hyp p D0 wd φ α β) {x y : Fin 4 → ℝ} (hx : x ∈ K p φ α β) (hy : y ∈ K p φ α β)
    (s3 : x 0 + x 1 + x 3 ≤ p.r3) (a : y 0 < x 0) (b : y 1 < x 1) (c : y 3 < x 3) : False := by
  cases α
  · refine noYp H.uv (K_uv hx) (K_uv hy) ?_ a c b
    show x 0 + x 3 + x 1 ≤ p.r3
    linarith
  · exact noYp H hx hy s3 a b c

theorem internal (W : Game p w) (H : Hyp p D0 wd φ α β) {x y : Fin 4 → ℝ} (hx : x ∈ K p φ α β)
    (hy : y ∈ K p φ α β) : ¬ Dominates w x y := by
  rintro ⟨S, ne, le, lt⟩
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs H hy
  have tx := hx.1.2
  have ty := hy.1.2
  have all : ∀ S : Finset (Fin 4), S = ∅ ∨ (∃ i, S = {i}) ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨
      S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨ S = {0, 1, 2} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} ∨
      S = {0, 1, 3} ∨ S = univ := by decide
  have m : ∀ {a : Fin 4}, a ∈ S → y a < x a := fun h => lt _ h
  have two : ∀ i j : Fin 4, i ≠ j → S = {i, j} → x i + x j ≤ w {i, j} ∧ y i < x i ∧ y j < x j := by
    intro i j ij e
    rw [e, sum_pair ij] at le
    exact ⟨le, m (by rw [e]; simp), m (by rw [e]; simp)⟩
  have three : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → S = {i, j, k} →
      x i + x j + x k ≤ w {i, j, k} ∧ y i < x i ∧ y j < x j ∧ y k < x k := by
    intro i j k ij ik jk e
    rw [e, sum_insert (by simp [ij, ik]), sum_pair jk, ← add_assoc] at le
    exact ⟨le, m (by rw [e]; simp), m (by rw [e]; simp), m (by rw [e]; simp)⟩
  rcases all S with e | ⟨i, e⟩ | e | e | e | e | e | e | e | e | e | e | e
  · rw [e] at ne; exact not_nonempty_empty ne
  · rw [e, sum_singleton, W.single] at le
    have := m (a := i) (by rw [e]; simp)
    linarith [hy.1.1 i]
  · obtain ⟨s, a, b⟩ := two 0 1 (by decide) e
    rw [W.xv] at s; linarith
  · obtain ⟨s, a, b⟩ := two 0 2 (by decide) e
    rw [W.xy] at s; linarith
  · obtain ⟨s, a, b⟩ := two 0 3 (by decide) e
    rw [W.xu] at s; linarith
  · obtain ⟨s, a, b⟩ := two 1 2 (by decide) e
    rw [W.vy] at s; linarith
  · obtain ⟨s, a, b⟩ := two 1 3 (by decide) e
    rw [W.vu] at s; linarith
  · obtain ⟨s, a, b⟩ := two 2 3 (by decide) e
    rw [W.yu] at s; linarith
  · obtain ⟨s, a, b, c⟩ := three 0 1 2 (by decide) (by decide) (by decide) e
    rw [W.tu] at s
    exact noU H hx hy (by linarith) a b c
  · obtain ⟨s, a, b, c⟩ := three 0 2 3 (by decide) (by decide) (by decide) e
    rw [W.tv] at s
    exact noU H.uv (K_uv hx) (K_uv hy) (show p.h1 ≤ x 1 by linarith) a c b
  · obtain ⟨s, a, b, c⟩ := three 1 2 3 (by decide) (by decide) (by decide) e
    rw [W.tx] at s
    refine noY H.xy (K_xy hx) (K_xy hy) ?_ b a c
    show x 2 + x 1 + x 3 ≤ p.r0
    linarith
  · obtain ⟨s, a, b, c⟩ := three 0 1 3 (by decide) (by decide) (by decide) e
    rw [W.ty] at s
    exact noY H hx hy s a b c
  · rw [e, W.all, Fin.sum_univ_four] at le
    have l0 := m (a := 0) (by rw [e]; simp)
    have l1 := m (a := 1) (by rw [e]; simp)
    have l2 := m (a := 2) (by rw [e]; simp)
    have l3 := m (a := 3) (by rw [e]; simp)
    linarith

/-! ## External stability: violated pairs -/

/-- `z_X + z_Y < v(XY)`: a surface point, whatever the total of `z`. -/
lemma pXY (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i)
    (viol : z 0 + z 2 < p.axy) : Cl p φ α β w z := by
  obtain ⟨q0, f0, f3⟩ := H.g.facts
  have n0 := z0 0
  have n2 := z0 2
  have G := H.g
  set t := (p.axy - z 0 - z 2) / 2 with ht
  have t0 : 0 < t := by rw [ht]; linarith
  have bX : max (max (p.axu - (z 0 + t)) (p.ayu - (z 2 + t))) p.h2 ≤ p.q / 4 :=
    max_le (max_le (by linarith [G.g3c]) (by linarith [G.g3f])) G.g3h
  have bM : max (max (p.axv - (z 0 + t)) (p.avy - (z 2 + t))) p.h1 ≤ p.q / 4 :=
    max_le (max_le (by linarith [G.g3a]) (by linarith [G.g3d])) G.g3g
  obtain ⟨u, _, _, _, m⟩ := surfAt H (z 0 + t) (z 2 + t) _ _ (by linarith) (by linarith)
    (by linarith) rfl rfl (by linarith [G.g3b])
  refine by2 m 0 2 (by decide) (show z 0 < z 0 + t by linarith)
    (show z 2 < z 2 + t by linarith) ?_
  rw [W.xy]
  show z 0 + t + (z 2 + t) ≤ p.axy
  linarith

lemma pvu (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i)
    (viol : z 1 + z 3 < p.avu) : Cl p φ α β w z := by
  obtain ⟨q0, f0, f3⟩ := H.g.facts
  have G := H.g
  have k := H.kap
  have n1 := z0 1
  have n3 := z0 3
  set t := (p.avu - z 1 - z 3) / 2 with ht
  have t0 : 0 < t := by rw [ht]; linarith
  set X := (p.q - p.avu) / 2 with hX
  set v := z 1 + t with hv
  set u := z 3 + t with hu
  have s : v + u = p.avu := by rw [hv, hu, ht]; ring
  have v0 : 0 ≤ v := by linarith
  have u0 : 0 ≤ u := by linarith
  have aq : p.avu ≤ p.q / 4 := G.g3e
  have X0 : 3 * p.q / 8 ≤ X := by rw [hX]; linarith
  have r3X : p.r3 ≤ X := by
    have := G.g6h
    have := G.g6e
    have := G.wd0
    rw [hX]; linarith
  have r0X : p.r0 ≤ X := by
    have := G.g6g
    have := G.g6e
    have := G.wd0
    rw [hX]; linarith
  have pay : Pay p ![X, v, X, u] := mk_pay _ _ _ _ (by linarith) v0 (by linarith) u0
    (by rw [hX]; linarith)
  have pr : Pairs p ![X, v, X, u] := mk_pairs _ _ _ _ (by linarith [G.g3a])
    (by linarith [G.g3b]) (by linarith [G.g3c]) (by linarith [G.g3d]) (by linarith)
    (by linarith [G.g3f])
  have h10 := G.h10
  have h20 := G.h20
  have l : Low p α β ![X, v, X, u] := by
    by_cases c : p.h2 ≤ u
    · refine Or.inr (Or.inl ⟨s, c, fun _ _ => ?_, fun _ _ => ?_⟩)
      · show p.r3 - p.h1 ≤ X + u; linarith
      · show p.r0 - p.h1 ≤ X + u; linarith
    · rw [not_le] at c
      have c' : p.h1 ≤ v := by linarith
      refine Or.inr (Or.inr (Or.inl ⟨s, c', fun _ _ => ?_, fun _ _ => ?_⟩))
      · show p.r3 - p.h2 ≤ X + v; linarith
      · show p.r0 - p.h2 ≤ X + v; linarith
  refine by2 (low_mem pay pr l) 1 3 (by decide) (show z 1 < v by linarith)
    (show z 3 < u by linarith) ?_
  rw [W.vu]
  exact s.le

/-- `z_X + z_v < v(Xv)`, `vu` not violated. -/
lemma pXv (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i)
    (sz : z 0 + z 1 + z 2 + z 3 = p.q) (vu : p.avu ≤ z 1 + z 3) (viol : z 0 + z 1 < p.axv) :
    Cl p φ α β w z := by
  obtain ⟨q0, f0, f3⟩ := H.g.facts
  have G := H.g
  have k := H.kap
  have n0 := z0 0
  have n1 := z0 1
  have n2 := z0 2
  have n3 := z0 3
  have h10 := G.h10
  have h20 := G.h20
  have om0 := G.wd0
  have fin : ∀ y ∈ K p φ α β, z 0 < y 0 → z 1 < y 1 → y 0 + y 1 ≤ p.axv → Cl p φ α β w z :=
    fun y hy a b c => by2 hy 0 1 (by decide) a b (by rw [W.xv]; exact c)
  by_cases low : z 0 < p.axv - p.h1
  · -- a surface point with `v > h1`
    obtain ⟨t, ta, tb⟩ : ∃ t, z 0 < t ∧ t < min (p.axv - p.h1) (p.axv - z 1) :=
      exists_between (lt_min low (by linarith))
    have t1 := lt_of_lt_of_le tb (min_le_left _ _)
    have t2 := lt_of_lt_of_le tb (min_le_right _ _)
    have tq : t ≤ p.q / 4 := by linarith [G.g3a]
    set u := max (p.axu - t) p.h2 with hu
    have uq : u ≤ p.q / 4 := max_le (by linarith [G.g3c]) G.g3h
    have u0 : 0 ≤ u := h20.trans (le_max_right _ _)
    set Y := p.q - t - (p.axv - t) - u with hY
    have Yb : p.q / 4 + p.q / 4 ≤ Y := by rw [hY]; linarith [G.g3a]
    have e1 : u = max (max (p.axu - t) (p.ayu - Y)) p.h2 := by
      have : p.ayu - Y ≤ p.h2 := by linarith [G.g3f]
      rw [hu, max_assoc, max_eq_right this]
    have e2 : p.axv - t = max (max (p.axv - t) (p.avy - Y)) p.h1 := by
      have a : p.avy - Y ≤ p.axv - t := by linarith [G.g3d]
      rw [max_eq_left a, max_eq_left (by linarith)]
    have m := surfFloor H t Y u (p.axv - t) (by linarith) (by linarith) (by linarith [G.g3b])
      e1 e2 (by rw [hY]; ring)
    exact fin _ m ta (show z 1 < p.axv - t by linarith) (show t + (p.axv - t) ≤ p.axv by linarith)
  rw [not_lt] at low
  have z1h : z 1 < p.h1 := by linarith
  -- the upper strip and the `X-u` sliver
  have strip : ∀ t, z 0 < t → t < p.axv - z 1 →
      (α = true → VY p → p.r3 - p.h1 ≤ t + (p.avu - (p.axv - t))) → Cl p φ α β w z := by
    intro t ta tb cut
    have tq : t ≤ p.q / 4 := by linarith [G.g3a]
    set v := p.axv - t with hv
    have v0 : 0 ≤ v := by linarith
    have vz : z 1 < v := by linarith
    have vh : v < p.h1 := by linarith
    by_cases c : p.axu - t ≤ p.avu - v
    · set u := p.avu - v with hu
      have uh : p.h2 < u := by linarith
      set Y := p.q - p.avu - t with hY
      have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith [G.g3e]
      have pay : Pay p ![t, v, Y, u] := mk_pay _ _ _ _ (by linarith) v0 (by linarith)
        (by linarith) (by rw [hY, hu]; ring)
      have pr : Pairs p ![t, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith [G.g3b])
        (by linarith) (by linarith [G.g3d]) (by linarith) (by linarith [G.g3f])
      have l : Low p α β ![t, v, Y, u] := by
        refine Or.inr (Or.inl ⟨show v + u = p.avu by rw [hu]; ring, uh.le, cut, fun _ _ => ?_⟩)
        show p.r0 - p.h1 ≤ Y + u
        have := G.g6g
        have := G.g6e
        linarith [G.g3g]
      exact fin _ (low_mem pay pr l) ta vz (show t + v ≤ p.axv by rw [hv]; linarith)
    · rw [not_le] at c
      set u := p.axu - t with hu
      have uh : p.h2 < u := by linarith
      set Y := p.q - p.axu - v with hY
      have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith [G.g3c, G.g3g]
      have pay : Pay p ![t, v, Y, u] := mk_pay _ _ _ _ (by linarith) v0 (by linarith)
        (by linarith) (by rw [hY, hu]; ring)
      have pr : Pairs p ![t, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith [G.g3b])
        (by linarith) (by linarith [G.g3d]) (by linarith) (by linarith [G.g3f])
      have l : Low p α β ![t, v, Y, u] := by
        refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        refine ⟨show p.axv - p.h1 ≤ t by linarith, show t ≤ p.axu - p.h2 by linarith,
          show t + u = p.axu by rw [hu]; ring, show p.avu - u ≤ v by linarith,
          show p.axv - t ≤ v by linarith, vh.le⟩
      exact fin _ (low_mem pay pr l) ta vz (show t + v ≤ p.axv by rw [hv]; linarith)
  by_cases cv : α = true ∧ VY p
  swap
  · obtain ⟨t, ta, tb⟩ : ∃ t, z 0 < t ∧ t < p.axv - z 1 := exists_between (by linarith)
    exact strip t ta tb (fun a v => absurd ⟨a, v⟩ cv)
  obtain ⟨at', vy⟩ := cv
  subst at'
  have e34 : E3 p ≤ E4 p := H.o.b rfl vy.1
  have e30 := vy.1
  have e40 := vy.2
  have e3d : E3 p = p.r3 - p.axv - p.h2 := rfl
  have e4d : E4 p = p.r3 - p.axu - p.h1 := rfl
  by_cases big : z 1 < p.h1 - E3 p / 2
  · obtain ⟨t, ta, tb⟩ : ∃ t, max (z 0) (p.axv - p.h1 + E3 p / 2) < t ∧ t < p.axv - z 1 :=
      exists_between (max_lt (by linarith) (by linarith))
    have t1 := lt_of_le_of_lt (le_max_left _ _) ta
    have t2 := lt_of_le_of_lt (le_max_right _ _) ta
    exact strip t t1 tb (fun _ _ => by linarith)
  rw [not_lt] at big
  rcases lt_or_eq_of_le vu with gt | eq
  · -- coalition `XvY`
    have z2b : z 2 < p.q - p.axv - p.h2 := by linarith
    obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min (min ((z 1 + z 3 - p.avu) / 2)
        (p.q - p.axv - p.h2 - z 2)) (min (p.axv - z 0 - z 1) (E3 p / 2)) :=
      exists_between (lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (by linarith)))
    have t1 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_left _ _))
    have t2 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_right _ _))
    have t3 := lt_of_lt_of_le tb ((min_le_right _ _).trans (min_le_left _ _))
    have t4 := lt_of_lt_of_le tb ((min_le_right _ _).trans (min_le_right _ _))
    set X := z 0 + t with hX
    set Y := max (z 2 + t) (p.q - p.r3) with hY
    set u := p.q - X - p.h1 - Y with hu
    have Y1 : z 2 + t ≤ Y := le_max_left _ _
    have Y2 : p.q - p.r3 ≤ Y := le_max_right _ _
    have uu : p.h2 < u ∧ p.axu ≤ X + u := by
      rcases max_cases (z 2 + t) (p.q - p.r3) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [hu, hY, e, hX]; exact ⟨by linarith, by linarith⟩
      · rw [hu, hY, e, hX]; exact ⟨by linarith, by linarith⟩
    have m := capV H X Y u (by linarith) Y2 uu.1.le uu.2 (by linarith) (by rw [hu]; ring)
    refine by3 m 0 1 2 (by decide) (by decide) (by decide) (show z 0 < X by linarith)
      (show z 1 < p.h1 from z1h) (show z 2 < Y by linarith) ?_
    rw [W.tu]
    show X + p.h1 + Y ≤ p.q - p.h2
    linarith [uu.1]
  · -- coalition `Xvu`
    obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min ((p.r3 - p.h1 - z 0 - z 3) / 2)
        ((p.r3 - p.h1 - p.axu) / 2) :=
      exists_between (lt_min (by linarith) (by linarith))
    have t1 := lt_of_lt_of_le tb (min_le_left _ _)
    have t2 := lt_of_lt_of_le tb (min_le_right _ _)
    set X := z 0 + t with hX
    set u := max (z 3 + t) (p.axu - X) with hu
    set Y := p.q - X - p.h1 - u with hY
    have u1 : z 3 + t ≤ u := le_max_left _ _
    have u2 : p.axu - X ≤ u := le_max_right _ _
    have Xu : X + u ≤ p.r3 - p.h1 := by
      rcases max_cases (z 3 + t) (p.axu - X) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [hu, e, hX]; linarith
      · rw [hu, e]; linarith
    have m := capV H X Y u (by linarith) (by rw [hY]; linarith) (by linarith) (by linarith)
      (by linarith) (by rw [hY]; ring)
    refine by3 m 0 1 3 (by decide) (by decide) (by decide) (show z 0 < X by linarith)
      (show z 1 < p.h1 from z1h) (show z 3 < u by linarith) ?_
    rw [W.ty]
    show X + p.h1 + u ≤ p.r3
    linarith

/-! ## External stability: all pairs hold -/

/-- `z_u >= h2`, `z_v >= h1`. -/
lemma above (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (u2 : p.h2 ≤ z 3) (v1 : p.h1 ≤ z 1) : Cl p φ α β w z := by
  have G := H.g
  have z0 := pay.1
  have sz := pay.2
  have h10 := G.h10
  have h20 := G.h20
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pr
  have n0 := z0 0
  have n2 := z0 2
  set L := max (max (p.axu - z 0) (p.ayu - z 2)) p.h2 with hL
  set M := max (max (p.axv - z 0) (p.avy - z 2)) p.h1 with hM
  have Lz : L ≤ z 3 := max_le (max_le (by linarith) (by linarith)) u2
  have Mz : M ≤ z 1 := max_le (max_le (by linarith) (by linarith)) v1
  set R := p.q - z 0 - z 2 with hR
  have R13 : R = z 1 + z 3 := by rw [hR]; linarith
  obtain ⟨u, hu, ul, ur, m⟩ := surfAt H (z 0) (z 2) L M n0 n2 x02 hL hM (by linarith)
  set a := (p.q - z 0 - z 2 + φ (z 0 - z 2)) / 2 with ha
  have shift : ∀ t : ℝ, 0 ≤ t →
      let L' := max (max (p.axu - (z 0 + t)) (p.ayu - (z 2 + t))) p.h2
      let M' := max (max (p.axv - (z 0 + t)) (p.avy - (z 2 + t))) p.h1
      L' ≤ L ∧ L - t ≤ L' ∧ M' ≤ M ∧ M - t ≤ M' := by
    intro t t0 L' M'
    have k : ∀ A B C : ℝ, max (max (A - t) (B - t)) C ≤ max (max A B) C ∧
        max (max A B) C - t ≤ max (max (A - t) (B - t)) C := by
      intro A B C
      refine ⟨max_le_max (max_le_max (by linarith) (by linarith)) le_rfl, ?_⟩
      rw [sub_le_iff_le_add]
      refine max_le (max_le ?_ ?_) ?_
      · have := (le_max_left (A - t) (B - t)).trans (le_max_left _ C); linarith
      · have := (le_max_right (A - t) (B - t)).trans (le_max_left _ C); linarith
      · have := le_max_right (max (A - t) (B - t)) C; linarith
    have e1 : L' = max (max (p.axu - z 0 - t) (p.ayu - z 2 - t)) p.h2 := by
      simp only [L', sub_sub]
    have e2 : M' = max (max (p.axv - z 0 - t) (p.avy - z 2 - t)) p.h1 := by
      simp only [M', sub_sub]
    rw [e1, e2]
    exact ⟨(k _ _ _).1, (k _ _ _).2, (k _ _ _).1, (k _ _ _).2⟩
  rcases lt_trichotomy u (z 3) with lt | eq | gt
  · set t := (z 3 - u) / 4 with ht
    have t0 : 0 < t := by rw [ht]; linarith
    obtain ⟨s1, s2, s3, s4⟩ := shift t t0.le
    obtain ⟨u', hu', ul', ur', m'⟩ := surfAt H (z 0 + t) (z 2 + t) _ _ (by linarith)
      (by linarith) (by linarith) rfl rfl (by rw [ht] at *; linarith)
    have d : z 0 + t - (z 2 + t) = z 0 - z 2 := by ring
    have le : u' ≤ u := by
      rw [hu', hu, d]
      refine max_le_max s1 (min_le_min ?_ ?_)
      · rw [ha]; linarith
      · linarith
    have v1' : z 1 < p.q - (z 0 + t) - (z 2 + t) - u' := by rw [ht] at *; linarith
    refine by3 m' 0 1 2 (by decide) (by decide) (by decide) (show z 0 < z 0 + t by linarith)
      v1' (show z 2 < z 2 + t by linarith) ?_
    rw [W.tu]
    show z 0 + t + (p.q - (z 0 + t) - (z 2 + t) - u') + (z 2 + t) ≤ p.q - p.h2
    have : p.h2 ≤ u' := (le_max_right _ _).trans ul'
    linarith
  · have v : p.q - z 0 - z 2 - u = z 1 := by linarith
    rw [v, eq] at m
    have e : z = ![z 0, z 1, z 2, z 3] := by
      funext i; fin_cases i <;> rfl
    exact Or.inl (e ▸ m)
  · set t := (u - z 3) / 4 with ht
    have t0 : 0 < t := by rw [ht]; linarith
    obtain ⟨s1, s2, s3, s4⟩ := shift t t0.le
    obtain ⟨u', hu', ul', ur', m'⟩ := surfAt H (z 0 + t) (z 2 + t) _ _ (by linarith)
      (by linarith) (by linarith) rfl rfl (by rw [ht] at *; linarith)
    have d : z 0 + t - (z 2 + t) = z 0 - z 2 := by ring
    have ge : u - 2 * t ≤ u' := by
      rw [hu', hu, d, sub_le_iff_le_add]
      refine max_le ?_ ?_
      · have := le_max_left (max (max (p.axu - (z 0 + t)) (p.ayu - (z 2 + t))) p.h2)
          (min ((p.q - (z 0 + t) - (z 2 + t) + φ (z 0 - z 2)) / 2)
            (p.q - (z 0 + t) - (z 2 + t) - max (max (p.axv - (z 0 + t)) (p.avy - (z 2 + t))) p.h1))
        linarith
      · rw [← sub_le_iff_le_add]
        refine le_trans ?_ (le_max_right _ _)
        refine le_min ?_ ?_
        · have := min_le_left a (R - M)
          rw [ha] at this ⊢; linarith
        · have := min_le_right a (R - M)
          linarith
    have u3 : z 3 < u' := by rw [ht] at *; linarith
    refine by3 m' 0 2 3 (by decide) (by decide) (by decide) (show z 0 < z 0 + t by linarith)
      (show z 2 < z 2 + t by linarith) u3 ?_
    rw [W.tv]
    show z 0 + t + (z 2 + t) + u' ≤ p.q - p.h1
    have : p.h1 ≤ p.q - (z 0 + t) - (z 2 + t) - u' := by
      have a := le_max_right (max (p.axv - (z 0 + t)) (p.avy - (z 2 + t))) p.h1
      linarith
    linarith

/-- `z_v < h1` and `z` on the strip `z_v + z_u = a_vu`. -/
lemma onStrip (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (v1 : z 1 < p.h1) (s : z 1 + z 3 = p.avu) : Cl p φ α β w z := by
  have G := H.g
  have k := H.kap
  have h10 := G.h10
  have h20 := G.h20
  have z0 := pay.1
  have sz := pay.2
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pr
  have u2 : p.h2 < z 3 := by linarith
  -- a side whose cut fails: a surface point of the cap dominates
  have side : ∀ {p : P} {φ : ℝ → ℝ} {β : Bool} {w : Finset (Fin 4) → ℝ}, Game p w →
      Hyp p D0 wd φ true β → ∀ {z : Fin 4 → ℝ}, Pay p z → Pairs p z → z 1 < p.h1 →
      p.h2 < z 3 → z 0 + z 3 < p.r3 - p.h1 → Cl p φ true β w z := by
    intro p φ β w W H z pay pr v1 u2 bad
    have G := H.g
    have h10 := G.h10
    have h20 := G.h20
    have z0 := pay.1
    obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pr
    have n0 := z0 0
    set t := (p.r3 - p.h1 - z 0 - z 3) / 4 with ht
    have t0 : 0 < t := by rw [ht]; linarith
    have m := capV H (z 0 + t) (p.q - (z 0 + t) - p.h1 - (z 3 + t)) (z 3 + t) (by linarith)
      (by rw [ht]; linarith) (by linarith) (by linarith) (by linarith) (by ring)
    refine by3 m 0 1 3 (by decide) (by decide) (by decide) (show z 0 < z 0 + t by linarith)
      v1 (show z 3 < z 3 + t by linarith) ?_
    rw [W.ty]
    show z 0 + t + p.h1 + (z 3 + t) ≤ p.r3
    rw [ht]; linarith
  by_cases cy : α = true ∧ VY p ∧ z 0 + z 3 < p.r3 - p.h1
  · obtain ⟨a, _, bad⟩ := cy
    subst a
    exact side W H pay ⟨x01, x02, x03, x12, x13, x23⟩ v1 u2 bad
  by_cases cx : β = true ∧ VX p ∧ z 2 + z 3 < p.r0 - p.h1
  · obtain ⟨b, _, bad⟩ := cx
    subst b
    refine Cl_xy (side (game_xy W) H.xy (z := z ∘ ρ) ?_ ?_ v1 u2 bad)
    · refine ⟨fun i => pay.1 _, ?_⟩
      show z 2 + z 1 + z 0 + z 3 = p.q
      linarith
    · show p.avy ≤ z 2 + z 1 ∧ p.axy ≤ z 2 + z 0 ∧ p.ayu ≤ z 2 + z 3 ∧ p.axv ≤ z 1 + z 0 ∧
        p.avu ≤ z 1 + z 3 ∧ p.axu ≤ z 0 + z 3
      exact ⟨by linarith, by linarith, x23, by linarith, x13, x03⟩
  refine Or.inl (low_mem pay ⟨x01, x02, x03, x12, x13, x23⟩
    (Or.inr (Or.inl ⟨s, u2.le, fun a v => ?_, fun b v => ?_⟩)))
  · exact not_lt.1 fun c => cy ⟨a, v, c⟩
  · exact not_lt.1 fun c => cx ⟨b, v, c⟩

/-- (c): `z_v < h1`, both caps not exceeded. -/
lemma inner (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (v1 : z 1 < p.h1) (s : p.avu < z 1 + z 3) (c0 : z 0 ≤ p.q - p.r0)
    (c2 : z 2 ≤ p.q - p.r3) : Cl p φ α β w z := by
  obtain ⟨q0, f0, f3⟩ := H.g.facts
  have G := H.g
  have k := H.kap
  have h10 := G.h10
  have h20 := G.h20
  have om0 := G.wd0
  have z0 := pay.1
  have sz := pay.2
  have n0 := z0 0
  have n1 := z0 1
  have n2 := z0 2
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pr
  have u2 : p.h2 < z 3 := by linarith
  rcases lt_or_eq_of_le x03 with a03 | a03
  swap
  · refine Or.inl (low_mem pay ⟨x01, x02, x03, x12, x13, x23⟩
      (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    exact ⟨by linarith, by linarith, a03.symm, by linarith, by linarith, v1.le⟩
  rcases lt_or_eq_of_le x23 with a23 | a23
  swap
  · refine Or.inl (low_mem pay ⟨x01, x02, x03, x12, x13, x23⟩
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    exact ⟨by linarith, by linarith, a23.symm, by linarith, by linarith, v1.le⟩
  obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min (min ((z 0 + z 3 - p.axu) / 4)
      ((z 2 + z 3 - p.ayu) / 4)) (min ((z 1 + z 3 - p.avu) / 4) ((p.h1 - z 1) / 4)) :=
    exists_between (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith)))
  have t1 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_left _ _))
  have t2 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_right _ _))
  have t3 := lt_of_lt_of_le tb ((min_le_right _ _).trans (min_le_left _ _))
  have t4 := lt_of_lt_of_le tb ((min_le_right _ _).trans (min_le_right _ _))
  set v := z 1 + t with hv
  set u := p.avu - v with hu
  have vh : v < p.h1 := by linarith
  have v0 : 0 ≤ v := by linarith
  have uh : p.h2 < u := by linarith
  set l0 := max (z 0 + t) (p.axu - u) with hl0
  set l2 := max (z 2 + t) (p.ayu - u) with hl2
  set u0 := p.q - p.r0 + (p.h1 - v) with hu0
  set u2' := p.q - p.r3 + (p.h1 - v) with hu2
  have r0q : p.r0 ≤ p.q / 2 := by linarith
  have r3q : p.r3 ≤ p.q / 2 := by linarith
  have hu0q : p.avu ≤ p.q / 4 := G.g3e
  have l0u : l0 ≤ u0 := max_le (by linarith) (by linarith [G.g3c])
  have l2u : l2 ≤ u2' := max_le (by linarith) (by linarith [G.g3f])
  have sum_l : l0 + l2 ≤ p.q - p.avu := by
    have u0' : 0 ≤ u := by linarith
    rcases max_cases (z 0 + t) (p.axu - u) with ⟨e0, _⟩ | ⟨e0, _⟩ <;>
    rcases max_cases (z 2 + t) (p.ayu - u) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [hl0, hl2, e0, e2]
    · linarith
    · linarith
    · linarith
    · linarith [G.g3c, G.g3f]
  have sum_u : p.q - p.avu ≤ u0 + u2' := by linarith
  set Y0 := max l0 (p.q - p.avu - u2') with hY0
  have a1 : l0 ≤ Y0 := le_max_left _ _
  have a2 : p.q - p.avu - u2' ≤ Y0 := le_max_right _ _
  have a3 : Y0 ≤ u0 := max_le l0u (by linarith)
  have a4 : Y0 ≤ p.q - p.avu - l2 := max_le (by linarith) (by linarith)
  set Y2 := p.q - p.avu - Y0 with hY2
  have b0 : z 0 < Y0 := lt_of_lt_of_le (show z 0 < z 0 + t by linarith)
    ((le_max_left _ _).trans a1)
  have b0' : p.axu - u ≤ Y0 := (le_max_right _ _).trans a1
  have b2l : l2 ≤ Y2 := by linarith
  have b2 : z 2 < Y2 := lt_of_lt_of_le (show z 2 < z 2 + t by linarith)
    ((le_max_left _ _).trans b2l)
  have b2' : p.ayu - u ≤ Y2 := (le_max_right _ _).trans b2l
  have payy : Pay p ![Y0, v, Y2, u] := mk_pay _ _ _ _ (by linarith) v0 (by linarith)
    (by linarith) (by rw [hY2, hu]; ring)
  have pry : Pairs p ![Y0, v, Y2, u] := mk_pairs _ _ _ _ (by linarith)
    (by have := G.g3b; have := G.g3e; linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have l : Low p α β ![Y0, v, Y2, u] := by
    refine Or.inr (Or.inl ⟨show v + u = p.avu by rw [hu]; ring, uh.le, fun _ _ => ?_,
      fun _ _ => ?_⟩)
    · show p.r3 - p.h1 ≤ Y0 + u
      linarith
    · show p.r0 - p.h1 ≤ Y2 + u
      linarith
  refine by3 (low_mem payy pry l) 0 1 2 (by decide) (by decide) (by decide) b0
    (show z 1 < v by linarith) b2 ?_
  rw [W.tu]
  show Y0 + v + Y2 ≤ p.q - p.h2
  linarith

/-- (d): over the `Y`-cap, `alpha = +1`. -/
lemma capY (W : Game p w) (H : Hyp p D0 wd φ true β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (one : z 1 < p.h1 ∨ z 3 < p.h2) (big : p.q - p.r3 < z 2) :
    Cl p φ true β w z := by
  obtain ⟨q0, f0, f3⟩ := H.g.facts
  have G := H.g
  have k := H.kap
  have h10 := G.h10
  have h20 := G.h20
  have om0 := G.wd0
  have z0 := pay.1
  have sz := pay.2
  have n0 := z0 0
  have n3 := z0 3
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pr
  have r3q : p.r3 ≤ p.q / 2 := by linarith
  have e3d : E3 p = p.r3 - p.axv - p.h2 := rfl
  have e4d : E4 p = p.r3 - p.axu - p.h1 := rfl
  rcases one with v1 | u2
  · have u2 : p.h2 < z 3 := by linarith
    rcases lt_or_eq_of_le (show p.avu ≤ z 1 + z 3 from x13) with s | s
    swap
    · exact onStrip W H pay ⟨x01, x02, x03, x12, x13, x23⟩ v1 s.symm
    have e3 : 0 < E3 p := by linarith
    have e34 : E3 p ≤ E4 p := H.o.b rfl e3
    have z2b : z 2 < p.q - p.h1 - p.axu := by linarith
    obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min ((z 1 + z 3 - p.avu) / 4)
        (p.q - p.h1 - p.axu - z 2) :=
      exists_between (lt_min (by linarith) (by linarith))
    have t1 := lt_of_lt_of_le tb (min_le_left _ _)
    have t2 := lt_of_lt_of_le tb (min_le_right _ _)
    set X := z 0 + t with hX
    set Y := z 2 + t with hY
    set u := p.q - X - p.h1 - Y with hu
    have uh : p.h2 < u := by linarith
    have m := capV H X Y u (by linarith) (by linarith) uh.le (by linarith) (by linarith)
      (by rw [hu]; ring)
    refine by3 m 0 1 2 (by decide) (by decide) (by decide) (show z 0 < X by linarith)
      v1 (show z 2 < Y by linarith) ?_
    rw [W.tu]
    show X + p.h1 + Y ≤ p.q - p.h2
    linarith
  · have v1 : p.h1 < z 1 := by linarith
    have slv : z 0 + z 1 = p.axv → Cl p φ true β w z := fun e =>
      Or.inl (low_mem pay ⟨x01, x02, x03, x12, x13, x23⟩
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by linarith, by linarith, e, by linarith, by linarith, u2.le⟩))))))
    rcases lt_or_eq_of_le x01 with a01 | a01
    swap
    · exact slv a01.symm
    rcases lt_or_eq_of_le (show p.avu ≤ z 1 + z 3 from x13) with s | s
    swap
    · refine Or.inl (low_mem pay ⟨x01, x02, x03, x12, x13, x23⟩
        (Or.inr (Or.inr (Or.inl ⟨s.symm, v1.le, fun c => absurd c (by decide), fun _ _ => ?_⟩))))
      have r0q : p.r0 ≤ p.q / 2 := by linarith
      have : p.r0 + p.r3 ≤ p.q := by linarith
      linarith
    obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min (min ((z 1 + z 3 - p.avu) / 4)
        ((z 0 + z 1 - p.axv) / 4)) (p.h2 - z 3) :=
      exists_between (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
    have t1 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_left _ _))
    have t2 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_right _ _))
    have t3 := lt_of_lt_of_le tb (min_le_right _ _)
    set u := z 3 + t with hu
    set v := p.avu - u with hv
    set Y := z 2 + t with hY
    set X := p.q - p.avu - Y with hX
    have vh : p.h1 < v := by linarith
    have Xz : z 0 < X := by linarith
    have Yb : p.q / 2 ≤ Y := by linarith
    have payy : Pay p ![X, v, Y, u] := mk_pay _ _ _ _ (by linarith) (by linarith) (by linarith)
      (by linarith) (by rw [hX, hv]; ring)
    have pry : Pairs p ![X, v, Y, u] := mk_pairs _ _ _ _ (by linarith)
      (by linarith [G.g3b]) (by linarith) (by linarith [G.g3d]) (by linarith)
      (by linarith [G.g3f])
    have l : Low p true β ![X, v, Y, u] := by
      refine Or.inr (Or.inr (Or.inl ⟨show v + u = p.avu by rw [hv]; ring, vh.le,
        fun c => absurd c (by decide), fun _ _ => ?_⟩))
      show p.r0 - p.h2 ≤ Y + v
      have r0q : p.r0 ≤ p.q / 2 := by linarith
      linarith
    refine by3 (low_mem payy pry l) 0 2 3 (by decide) (by decide) (by decide) Xz
      (show z 2 < Y by linarith) (show z 3 < u by linarith) ?_
    rw [W.tv]
    show X + Y + u ≤ p.q - p.h1
    linarith

lemma capY' (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (one : z 1 < p.h1 ∨ z 3 < p.h2) (big : p.q - p.r3 < z 2) :
    Cl p φ α β w z := by
  cases α
  swap
  · exact capY W H pay pr one big
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pr
  have sz := pay.2
  refine Cl_uv (capY (game_uv W) H.uv (z := z ∘ τ) ?_ ?_ one.symm big)
  · refine ⟨fun i => pay.1 _, ?_⟩
    show z 0 + z 3 + z 2 + z 1 = p.q
    linarith
  · show p.axu ≤ z 0 + z 3 ∧ p.axy ≤ z 0 + z 2 ∧ p.axv ≤ z 0 + z 1 ∧ p.ayu ≤ z 3 + z 2 ∧
      p.avu ≤ z 3 + z 1 ∧ p.avy ≤ z 2 + z 1
    exact ⟨x03, x02, x01, by linarith, by linarith, by linarith⟩

/-- Exactly `z_v < h1` below. -/
lemma belowV (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (v1 : z 1 < p.h1) : Cl p φ α β w z := by
  have k := H.kap
  have sz := pay.2
  have pr' := pr
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pr'
  by_cases c2 : p.q - p.r3 < z 2
  · exact capY' W H pay pr (Or.inl v1) c2
  rw [not_lt] at c2
  by_cases c0 : p.q - p.r0 < z 0
  · refine Cl_xy (capY' (game_xy W) H.xy (z := z ∘ ρ) ?_ ?_ (Or.inl v1) c0)
    · refine ⟨fun i => pay.1 _, ?_⟩
      show z 2 + z 1 + z 0 + z 3 = p.q
      linarith
    · show p.avy ≤ z 2 + z 1 ∧ p.axy ≤ z 2 + z 0 ∧ p.ayu ≤ z 2 + z 3 ∧ p.axv ≤ z 1 + z 0 ∧
        p.avu ≤ z 1 + z 3 ∧ p.axu ≤ z 0 + z 3
      exact ⟨by linarith, by linarith, x23, by linarith, x13, x03⟩
  rw [not_lt] at c0
  rcases lt_or_eq_of_le x13 with s | s
  · exact inner W H pay pr v1 s c0 c2
  · exact onStrip W H pay pr v1 s.symm

theorem external (W : Game p w) (H : Hyp p D0 wd φ α β) {z : Fin 4 → ℝ} (pay : Pay p z) :
    Cl p φ α β w z := by
  have sz := pay.2
  have z0 := pay.1
  have k := H.kap
  by_cases h02 : z 0 + z 2 < p.axy
  · exact pXY W H z0 h02
  by_cases h13 : z 1 + z 3 < p.avu
  · exact pvu W H z0 h13
  rw [not_lt] at h02 h13
  by_cases h01 : z 0 + z 1 < p.axv
  · exact pXv W H z0 sz h13 h01
  by_cases h03 : z 0 + z 3 < p.axu
  · refine Cl_uv (pXv (game_uv W) H.uv (z := z ∘ τ) (fun i => z0 _) ?_ ?_ h03)
    · show z 0 + z 3 + z 2 + z 1 = p.q
      linarith
    · show p.avu ≤ z 3 + z 1
      linarith
  by_cases h21 : z 2 + z 1 < p.avy
  · refine Cl_xy (pXv (game_xy W) H.xy (z := z ∘ ρ) (fun i => z0 _) ?_ h13 h21)
    show z 2 + z 1 + z 0 + z 3 = p.q
    linarith
  by_cases h23 : z 2 + z 3 < p.ayu
  · refine Cl_xy (Cl_uv (pXv (game_uv (game_xy W)) H.xy.uv (z := (z ∘ ρ) ∘ τ)
      (fun i => z0 _) ?_ ?_ h23))
    · show z 2 + z 3 + z 0 + z 1 = p.q
      linarith
    · show p.avu ≤ z 3 + z 1
      linarith
  rw [not_lt] at h01 h03 h21 h23
  have pr : Pairs p z := ⟨h01, h02, h03, by linarith, h13, h23⟩
  by_cases v1 : z 1 < p.h1
  · exact belowV W H pay pr v1
  rw [not_lt] at v1
  by_cases u2 : z 3 < p.h2
  · refine Cl_uv (belowV (game_uv W) H.uv (z := z ∘ τ) ?_ ?_ u2)
    · refine ⟨fun i => pay.1 _, ?_⟩
      show z 0 + z 3 + z 2 + z 1 = p.q
      linarith
    · show p.axu ≤ z 0 + z 3 ∧ p.axy ≤ z 0 + z 2 ∧ p.axv ≤ z 0 + z 1 ∧ p.ayu ≤ z 3 + z 2 ∧
        p.avu ≤ z 3 + z 1 ∧ p.avy ≤ z 2 + z 1
      exact ⟨h03, h02, h01, by linarith, by linarith, by linarith⟩
  rw [not_lt] at u2
  exact above W H pay pr u2 v1

/-- **Theorem K, reduced game.** -/
theorem stable (W : Game p w) (H : Hyp p D0 wd φ α β) : IsStable w (K p φ α β) := by
  have imp : ∀ x : Fin 4 → ℝ, x ∈ imputations w ↔ Pay p x := fun x => by
    unfold imputations Pay
    simp only [Set.mem_ofPred_eq, W.single, W.all, Fin.sum_univ_four]
    exact and_comm
  refine ⟨fun x hx => (imp x).2 hx.1, fun z hz => ⟨fun m => ?_, fun nd => ?_⟩⟩
  · rintro ⟨x, hx, d⟩
    exact internal W H hx m d
  · rcases external W H ((imp z).1 hz) with m | d
    · exact m
    · exact absurd d nd

/-- Below the total `q`: a dominator through a proper coalition. -/
theorem raise (W : Game p w) (H : Hyp p D0 wd φ α β) {s : Fin 4 → ℝ} (s0 : ∀ j, 0 ≤ s j)
    (low : ∑ j, s j < p.q) : ∃ y ∈ K p φ α β, ∃ P : Finset (Fin 4), P ≠ univ ∧ P.Nonempty ∧
      (∀ j ∈ P, s j < y j) ∧ ∑ j ∈ P, y j ≤ w P := by
  rw [Fin.sum_univ_four] at low
  set δ := p.q - (s 0 + s 1 + s 2 + s 3) with hδ
  have d0 : 0 < δ := by linarith
  obtain ⟨t, lt, tot, off⟩ : ∃ t : Fin 4 → ℝ, (∀ j, s j < t j) ∧ t 0 + t 1 + t 2 + t 3 = p.q ∧
      ¬ (t 1 = p.h1 ∧ t 3 = p.h2) := by
    by_cases c : s 1 + δ / 4 = p.h1
    · refine ⟨![s 0 + 3 * δ / 8, s 1 + δ / 8, s 2 + δ / 4, s 3 + δ / 4], fun j => ?_, ?_, ?_⟩
      · fin_cases j
        · show s 0 < s 0 + 3 * δ / 8; linarith
        · show s 1 < s 1 + δ / 8; linarith
        · show s 2 < s 2 + δ / 4; linarith
        · show s 3 < s 3 + δ / 4; linarith
      · show s 0 + 3 * δ / 8 + (s 1 + δ / 8) + (s 2 + δ / 4) + (s 3 + δ / 4) = p.q
        linarith
      · rintro ⟨h, _⟩
        change s 1 + δ / 8 = p.h1 at h
        linarith
    · refine ⟨![s 0 + δ / 4, s 1 + δ / 4, s 2 + δ / 4, s 3 + δ / 4], fun j => ?_, ?_, ?_⟩
      · fin_cases j
        · show s 0 < s 0 + δ / 4; linarith
        · show s 1 < s 1 + δ / 4; linarith
        · show s 2 < s 2 + δ / 4; linarith
        · show s 3 < s 3 + δ / 4; linarith
      · show s 0 + δ / 4 + (s 1 + δ / 4) + (s 2 + δ / 4) + (s 3 + δ / 4) = p.q
        linarith
      · rintro ⟨h, _⟩
        exact c h
  have pay : Pay p t := ⟨fun j => (s0 j).trans (lt j).le, tot⟩
  have proper : ∀ (y : Fin 4 → ℝ) (P : Finset (Fin 4)), P.Nonempty → ∑ j ∈ P, y j ≤ w P →
      (∀ j ∈ P, t j < y j) → P ≠ univ := by
    intro y P ne le h e
    subst e
    have := sum_lt_sum_of_nonempty ne h
    rw [Fin.sum_univ_four, tot] at this
    rw [W.all] at le
    linarith
  rcases external W H pay with m | ⟨y, hy, P, ne, le, h⟩
  swap
  · exact ⟨y, hy, P, proper y P ne le h, ne, fun j hj => (lt j).trans (h j hj), le⟩
  have pr := pairs H m
  have vu := pr.2.2.2.2.1
  have k := H.kap
  have : p.h2 < t 3 ∨ p.h1 < t 1 := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact off ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  rcases this with h | h
  · refine ⟨t, m, {0, 1, 2}, by decide, by decide, fun j _ => lt j, ?_⟩
    rw [W.tu, sum_insert (by decide), sum_pair (by decide), ← add_assoc]
    linarith
  · refine ⟨t, m, {0, 2, 3}, by decide, by decide, fun j _ => lt j, ?_⟩
    rw [W.tv, sum_insert (by decide), sum_pair (by decide), ← add_assoc]
    linarith

/-! ## The set as it is written in the text -/

/-- Core, surface, cut strips, slivers, and each wall when it is present. -/
def Ktext (p : P) (φ : ℝ → ℝ) (α β : Bool) : Set (Fin 4 → ℝ) :=
  {x | Pay p x ∧ (Core p x ∨ Surf2 p φ x ∨ (Pairs p x ∧
    (CutU p α β x ∨ CutV p α β x ∨ SlXu p x ∨ SlXv p x ∨ SlYu p x ∨ SlYv p x ∨
      (0 < E4 p ∧ x 1 = p.h1 ∧ x 3 ≤ p.h2 ∧ p.q - p.r3 ≤ x 2) ∨
      (0 < E3 p ∧ x 3 = p.h2 ∧ x 1 ≤ p.h1 ∧ p.q - p.r3 ≤ x 2) ∨
      (0 < E2 p ∧ x 1 = p.h1 ∧ x 3 ≤ p.h2 ∧ p.q - p.r0 ≤ x 0) ∨
      (0 < E1 p ∧ x 3 = p.h2 ∧ x 1 ≤ p.h1 ∧ p.q - p.r0 ≤ x 0))))}

theorem K_eq_text (H : Hyp p D0 wd φ α β) : Ktext p φ α β = K p φ α β := by
  have k := H.kap
  have G := H.g
  obtain ⟨q0, f0, f3⟩ := G.facts
  have om0 := G.wd0
  have h10 := G.h10
  have h20 := G.h20
  have mid : ∀ x : Fin 4 → ℝ, Pairs p x → x 1 ≤ p.h1 → x 3 ≤ p.h2 → Mid p x := by
    intro x pr a b
    have := pr.2.2.2.2.1
    exact ⟨by linarith, by linarith⟩
  ext x
  constructor
  · rintro ⟨pay, c | c | ⟨pr, c⟩⟩
    · obtain ⟨c1, c2, _, _, pr⟩ := c
      exact ⟨pay, Or.inr ⟨pr, Or.inl (mid x pr c2 c1)⟩⟩
    · exact ⟨pay, Or.inl c⟩
    refine ⟨pay, Or.inr ⟨pr, ?_⟩⟩
    rcases c with c | c | c | c | c | c | ⟨_, a, b, _⟩ | ⟨_, a, b, _⟩ | ⟨_, a, b, _⟩ | ⟨_, a, b, _⟩
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c)))))
    · exact Or.inl (mid x pr (by linarith) b)
    · exact Or.inl (mid x pr b (by linarith))
    · exact Or.inl (mid x pr (by linarith) b)
    · exact Or.inl (mid x pr b (by linarith))
  · rintro ⟨pay, c | ⟨pr, c⟩⟩
    · exact ⟨pay, Or.inr (Or.inl c)⟩
    refine ⟨pay, ?_⟩
    have tot := pay.2
    rcases c with ⟨m1, m3⟩ | c | c | c | c | c | c
    rotate_left
    · exact Or.inr (Or.inr ⟨pr, Or.inl c⟩)
    · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inl c)⟩)
    · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inl c))⟩)
    · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inr (Or.inl c)))⟩)
    · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))⟩)
    · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))⟩)
    by_cases c2 : p.q - p.r3 ≤ x 2
    · by_cases w3 : 0 < E3 p
      · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w3, m3, m1.le, c2⟩)))))))⟩)
      by_cases w4 : 0 < E4 p
      · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w4, m1, m3.le, c2⟩))))))⟩)
      -- side `Y` not violated: the point is in a strip
      refine Or.inr (Or.inr ⟨pr, Or.inl ⟨by linarith, m3.ge, fun _ v => absurd v.1 w3,
        fun _ _ => ?_⟩⟩)
      have : p.r0 + p.r3 ≤ p.q := by linarith
      linarith
    by_cases c0 : p.q - p.r0 ≤ x 0
    · by_cases w1 : 0 < E1 p
      · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨w1, m3, m1.le, c0⟩)))))))))⟩)
      by_cases w2 : 0 < E2 p
      · exact Or.inr (Or.inr ⟨pr, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w2, m1, m3.le, c0⟩))))))))⟩)
      refine Or.inr (Or.inr ⟨pr, Or.inl ⟨by linarith, m3.ge, fun _ _ => ?_,
        fun _ v => absurd v.1 w1⟩⟩)
      have : p.r0 + p.r3 ≤ p.q := by linarith
      linarith
    exact Or.inl ⟨m3.le, m1.le, (not_le.1 c0).le, (not_le.1 c2).le, pr⟩

/-- **Theorem K, reduced game, the set of the text**, signs as in the text. -/
theorem stableText (W : Game p w) (g : G0 p D0 wd) (kap : p.avu = p.h1 + p.h2) :
    IsStable w (Ktext p (Walls3.phi D0 wd (alpha p) (beta p)) (alpha p) (beta p)) := by
  have H : Hyp p D0 wd (Walls3.phi D0 wd (alpha p) (beta p)) (alpha p) (beta p) :=
    ⟨g, kap, phi_ok p D0 wd _ _ g.wd0 g.gwD, or4 p⟩
  rw [K_eq_text H]
  exact stable W H

end VNM.ThmK

#print axioms VNM.ThmK.stable
#print axioms VNM.ThmK.stableText
