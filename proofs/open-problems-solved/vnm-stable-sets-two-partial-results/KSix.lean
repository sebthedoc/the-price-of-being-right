import KReduced
import Assembly
import Labels
import Strip

/-!
Theorem K for six players (EXISTENCE v60, Appendices P and S): the underpaid step in both routes,
and with `Strip.joint` and the large-`b` theorems the whole near-equal statement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.ThmK

open VNM.Shape VNM.Walls VNM.Walls3

variable {p : P} {D0 wd : ℝ} {φ : ℝ → ℝ} {α β : Bool} {w : Finset (Fin 4) → ℝ}

/-! ## The surface function -/

structure Ph (D0 wd : ℝ) (φ : ℝ → ℝ) (α β : Bool) : Prop where
  lip : ∀ s t, φ s - φ t ≤ |s - t|
  mid : ∀ D, -D0 ≤ D → D ≤ D0 → φ D = clip wd D
  bd : ∀ D, -wd ≤ φ D ∧ φ D ≤ wd
  fl : α = false → ∀ D, D ≤ -D0 → φ D = -wd
  fr : β = true → ∀ D, D0 ≤ D → φ D = wd

lemma Ph.conj (F : Ph D0 wd φ α β) : Ph D0 wd (fun t => -φ (-t)) (!β) (!α) := by
  refine ⟨fun s t => ?_, fun D a b => ?_, fun D => ?_, fun h D d => ?_, fun h D d => ?_⟩
  · have := F.lip (-t) (-s)
    rw [show -t - -s = s - t by ring] at this
    linarith
  · have := F.mid (-D) (by linarith) (by linarith)
    have c : clip wd (-D) = -clip wd D := by
      have e : ∀ x : ℝ, clip wd x = max (-wd) (min x wd) := fun _ => rfl
      have w0 : -wd ≤ wd := by
        have := F.bd 0; linarith
      rw [e, e]
      rcases le_total D (-wd) with h | h
      · rw [min_eq_left (show D ≤ wd by linarith), max_eq_left h,
          min_eq_right (show wd ≤ -D by linarith), max_eq_right w0, neg_neg]
      rcases le_total wd D with h' | h'
      · rw [min_eq_right h', max_eq_right w0, min_eq_left (show -D ≤ wd by linarith),
          max_eq_left (show -D ≤ -wd by linarith)]
      · rw [min_eq_left h', max_eq_right h, min_eq_left (show -D ≤ wd by linarith),
          max_eq_right (show -wd ≤ -D by linarith)]
    rw [this, c, neg_neg]
  · have := F.bd (-D)
    exact ⟨by linarith, by linarith⟩
  · have b : β = true := by simpa using h
    show -φ (-D) = -wd
    rw [F.fr b (-D) (by linarith)]
  · have a : α = false := by simpa using h
    show -φ (-D) = wd
    rw [F.fl a (-D) (by linarith), neg_neg]

lemma ph_phi (p : P) (w0 : 0 < wd) (wD : wd ≤ D0) : Ph D0 wd (Walls3.phi D0 wd α β) α β := by
  have cl : ∀ t, -wd ≤ clip wd t ∧ clip wd t ≤ wd := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hi : ∀ t, wd ≤ t → clip wd t = wd := fun t h => by
    rw [clip, min_eq_right h, max_eq_right (by linarith)]
  have lo : ∀ t, t ≤ -wd → clip wd t = -wd := fun t h => by
    rw [clip, min_eq_left (by linarith), max_eq_left h]
  have A : ∀ D, -wd ≤ (if α then clip wd (-D - D0 - wd) else -wd) ∧
      (if α then clip wd (-D - D0 - wd) else -wd) ≤ wd := fun D => by
    cases α
    · exact ⟨le_rfl, by show -wd ≤ wd; linarith⟩
    · exact cl _
  have B : ∀ D, -wd ≤ (if β then wd else clip wd (D0 + wd - D)) ∧
      (if β then wd else clip wd (D0 + wd - D)) ≤ wd := fun D => by
    cases β
    · exact cl _
    · exact ⟨by show -wd ≤ wd; linarith, le_rfl⟩
  refine ⟨(phi_ok p D0 wd α β w0 wD).lip, fun D a b => ?_, fun D => ?_, fun h D d => ?_,
    fun h D d => ?_⟩
  · have a1 : (if α then clip wd (-D - D0 - wd) else -wd) = -wd := by
      cases α
      · rfl
      · exact lo _ (by linarith)
    have b1 : (if β then wd else clip wd (D0 + wd - D)) = wd := by
      cases β
      · exact hi _ (by linarith)
      · rfl
    unfold Walls3.phi
    rw [a1, b1, max_eq_left (cl D).1, min_eq_left (cl D).2]
  · unfold Walls3.phi
    exact ⟨le_min (le_trans (cl D).1 (le_max_left _ _)) (B D).1,
      le_trans (min_le_right _ _) (B D).2⟩
  · subst h
    unfold Walls3.phi
    simp only [Bool.false_eq_true, if_false]
    rw [lo D (by linarith), max_self, min_eq_left (B D).1]
  · subst h
    unfold Walls3.phi
    simp only [if_true]
    rw [hi D (by linarith), max_eq_left (A D).2, min_self]

/-! ## The `Xu` and `Yv` points -/

/-- A surface point above `(X0, U)` with `y_X + y_u ≤ q - B`. -/
lemma xuPoint (H : Hyp p D0 wd φ α β) (F : Ph D0 wd φ α β)
    (pw : p.axv ≤ wd ∧ p.axy ≤ wd ∧ p.axu ≤ wd ∧ p.avy ≤ wd ∧ p.avu ≤ wd ∧ p.ayu ≤ wd)
    (hw : p.h1 ≤ wd ∧ p.h2 ≤ wd) (wq : 2 * wd ≤ p.q) {B X0 U : ℝ} (wB : wd ≤ B)
    (x0 : wd ≤ X0) (u0 : wd ≤ U) (s : X0 + U < p.q - B)
    (lim : U < (p.q + (if D0 < X0 ∧ β = false then -wd else wd) - X0) / 2) :
    ∃ y ∈ K p φ α β, X0 < y 0 ∧ U < y 3 ∧ y 0 + y 3 ≤ p.q - B := by
  have G := H.g
  have h10 := G.h10
  have h20 := G.h20
  have om0 := G.wd0
  have wD := G.gwD
  obtain ⟨pxv, pxy, pxu, pvy, pvu, pyu⟩ := pw
  set phi0 := (if D0 < X0 ∧ β = false then -wd else wd) with hp0
  obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min (min ((p.q - B - X0 - U) / 4)
      (((p.q + phi0 - X0) / 2 - U) / 4)) (wd / 4) :=
    exists_between (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  have t1 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_left _ _))
  have t2 := lt_of_lt_of_le tb ((min_le_left _ _).trans (min_le_right _ _))
  have t3 := lt_of_lt_of_le tb (min_le_right _ _)
  set X := X0 + t with hX
  set f : ℝ → ℝ := fun Y => max (max (max (p.axu - X) (p.ayu - Y)) p.h2)
    (min ((p.q - X - Y + φ (X - Y)) / 2)
      (p.q - X - Y - max (max (p.axv - X) (p.avy - Y)) p.h1)) with hf
  have cphi : Continuous φ := by
    have : LipschitzWith 1 φ := by
      refine LipschitzWith.of_le_add fun a b => ?_
      have := F.lip a b
      rw [Real.dist_eq]; linarith
    exact this.continuous
  have cont : Continuous f := by
    simp only [hf]
    fun_prop
  set Y1 := p.q - X - max U (p.h1 + p.h2) with hY1
  have k := H.kap
  have mx : max U (p.h1 + p.h2) ≤ p.q - wd - X := by
    refine max_le (by linarith) ?_
    linarith
  have Y1w : wd ≤ Y1 := by rw [hY1]; linarith
  have lu1 : ∀ Y, 0 ≤ Y → max (max (p.axu - X) (p.ayu - Y)) p.h2 ≤ wd := fun Y y0 =>
    max_le (max_le (by linarith) (by linarith)) hw.2
  have lv1 : ∀ Y, 0 ≤ Y → max (max (p.axv - X) (p.avy - Y)) p.h1 ≤ wd := fun Y y0 =>
    max_le (max_le (by linarith) (by linarith)) hw.1
  have low : f Y1 ≤ U := by
    have l : max (max (p.axu - X) (p.ayu - Y1)) p.h2 = p.h2 :=
      max_eq_right (max_le (by linarith) (by linarith))
    have m : max (max (p.axv - X) (p.avy - Y1)) p.h1 = p.h1 :=
      max_eq_right (max_le (by linarith) (by linarith))
    simp only [hf, l, m]
    refine max_le (by linarith [hw.2]) (le_trans (min_le_right _ _) ?_)
    have : max U (p.h1 + p.h2) ≤ U + p.h1 := max_le (by linarith) (by linarith [hw.2])
    rw [hY1]; linarith
  have high : U + t < f 0 := by
    have ph : phi0 - t ≤ φ X := by
      by_cases c : X ≤ D0
      · have := F.mid X (by linarith) c
        have e : clip wd X = wd := by
          rw [clip, min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [this, e]
        have : phi0 ≤ wd := by
          rw [hp0]; split_ifs <;> linarith
        linarith
      rw [not_le] at c
      cases hβ : β
      swap
      · rw [F.fr hβ X c.le]
        have : phi0 ≤ wd := by
          rw [hp0]; split_ifs <;> linarith
        linarith
      by_cases c' : D0 < X0
      · have : phi0 = -wd := by rw [hp0, if_pos ⟨c', hβ⟩]
        linarith [(F.bd X).1]
      · rw [not_lt] at c'
        have e : φ D0 = wd := by
          rw [F.mid D0 (by linarith) le_rfl, clip, min_eq_right wD, max_eq_right (by linarith)]
        have l := F.lip D0 X
        rw [e, abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ X - D0 by linarith)] at l
        have : phi0 ≤ wd := by
          rw [hp0]; split_ifs <;> linarith
        linarith
    have m := lv1 0 le_rfl
    refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right _ _)
    · simp only [sub_zero]; linarith
    · linarith
  have Y10 : 0 ≤ Y1 := by linarith
  obtain ⟨Y, Yi, Yv⟩ : ∃ Y ∈ Set.Icc 0 Y1, f Y = U + t :=
    intermediate_value_Icc' Y10 cont.continuousOn ⟨by linarith, high.le⟩
  have Y0 := Yi.1
  have l := lu1 Y Y0
  have m := lv1 Y Y0
  have mm : min ((p.q - X - Y + φ (X - Y)) / 2)
      (p.q - X - Y - max (max (p.axv - X) (p.avy - Y)) p.h1) = U + t := by
    have e := Yv
    simp only [hf] at e
    rcases max_cases (max (max (p.axu - X) (p.ayu - Y)) p.h2)
      (min ((p.q - X - Y + φ (X - Y)) / 2)
        (p.q - X - Y - max (max (p.axv - X) (p.avy - Y)) p.h1)) with ⟨a, _⟩ | ⟨a, _⟩
    · linarith
    · linarith
  have room : max (max (p.axu - X) (p.ayu - Y)) p.h2 + max (max (p.axv - X) (p.avy - Y)) p.h1 ≤
      p.q - X - Y := by
    have := min_le_right ((p.q - X - Y + φ (X - Y)) / 2)
      (p.q - X - Y - max (max (p.axv - X) (p.avy - Y)) p.h1)
    linarith
  obtain ⟨u, hu, _, _, mem⟩ := surfAt H X Y _ _ (by linarith) Y0 (by linarith) rfl rfl room
  have eu : u = U + t := by
    rw [hu]; exact Yv
  refine ⟨_, mem, show X0 < X by linarith, show U < u by linarith, ?_⟩
  show X + u ≤ p.q - B
  linarith

/-! ## The exchange `X ↔ Y`, `v ↔ u` -/

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma σσ : ∀ i, σ (σ i) = i := by decide

lemma K_sg {y : Fin 4 → ℝ} (hy : y ∈ K (sxy (suv p)) (fun t => -φ (-t)) (!β) (!α)) :
    (y ∘ σ) ∈ K p φ α β := by
  have h1 := K_xy hy
  have h2 := K_uv h1
  simp only [neg_neg, Bool.not_not] at h2
  have e : (y ∘ ρ) ∘ τ = y ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [e] at h2
  exact h2

lemma Hyp.sg (H : Hyp p D0 wd φ α β) : Hyp (sxy (suv p)) D0 wd (fun t => -φ (-t)) (!β) (!α) :=
  H.uv.xy

/-- The `Yv` point. -/
lemma yvPoint (H : Hyp p D0 wd φ α β) (F : Ph D0 wd φ α β)
    (pw : p.axv ≤ wd ∧ p.axy ≤ wd ∧ p.axu ≤ wd ∧ p.avy ≤ wd ∧ p.avu ≤ wd ∧ p.ayu ≤ wd)
    (hw : p.h1 ≤ wd ∧ p.h2 ≤ wd) (wq : 2 * wd ≤ p.q) {B Y0 Z : ℝ} (wB : wd ≤ B)
    (y0 : wd ≤ Y0) (z0 : wd ≤ Z) (s : Y0 + Z < p.q - B)
    (lim : Z < (p.q + (if D0 < Y0 ∧ α = true then -wd else wd) - Y0) / 2) :
    ∃ y ∈ K p φ α β, Y0 < y 2 ∧ Z < y 1 ∧ y 2 + y 1 ≤ p.q - B := by
  obtain ⟨pxv, pxy, pxu, pvy, pvu, pyu⟩ := pw
  have lim' : Z < ((sxy (suv p)).q +
      (if D0 < Y0 ∧ (!α) = false then -wd else wd) - Y0) / 2 := by
    have e : ((!α) = false) = (α = true) := by cases α <;> simp
    simp only [e]; exact lim
  obtain ⟨y, hy, a, b, c⟩ := xuPoint H.sg F.conj
    (show p.ayu ≤ wd ∧ p.axy ≤ wd ∧ p.avy ≤ wd ∧ p.axu ≤ wd ∧ p.avu ≤ wd ∧ p.axv ≤ wd from
      ⟨pyu, pxy, pvy, pxu, pvu, pxv⟩) ⟨hw.2, hw.1⟩ wq wB y0 z0 s lim'
  exact ⟨y ∘ σ, K_sg hy, a, b, c⟩

/-! ## The underpaid step -/

/-- `y ∈ W` and a coalition that dominates `z` with the help of at most one of `d`, `e`. -/
def Und (K4 : Set (Fin 4 → ℝ)) (w vd ve : Finset (Fin 4) → ℝ) (cd ce : ℝ) (z : Fin 4 → ℝ)
    (zd ze : ℝ) : Prop :=
  ∃ y ∈ K4, ∃ P : Finset (Fin 4), P.Nonempty ∧ (∀ j ∈ P, z j < y j) ∧
    (∑ j ∈ P, y j ≤ w P ∨ (zd < cd ∧ ∑ j ∈ P, y j + cd ≤ vd P) ∨
      (ze < ce ∧ ∑ j ∈ P, y j + ce ≤ ve P))

section
variable {K4 : Set (Fin 4 → ℝ)} {vd ve : Finset (Fin 4) → ℝ} {cd ce zd ze : ℝ} {z y : Fin 4 → ℝ}

lemma und1 (hy : y ∈ K4) (i : Fin 4) (a : z i < y i)
    (h : y i ≤ w {i} ∨ (zd < cd ∧ y i + cd ≤ vd {i}) ∨ (ze < ce ∧ y i + ce ≤ ve {i})) :
    Und K4 w vd ve cd ce z zd ze := by
  refine ⟨y, hy, {i}, singleton_nonempty _, fun j hj => ?_, by rw [sum_singleton]; exact h⟩
  rw [mem_singleton.1 hj]; exact a

lemma und2 (hy : y ∈ K4) (i j : Fin 4) (ij : i ≠ j) (a : z i < y i) (b : z j < y j)
    (h : y i + y j ≤ w {i, j} ∨ (zd < cd ∧ y i + y j + cd ≤ vd {i, j}) ∨
      (ze < ce ∧ y i + y j + ce ≤ ve {i, j})) : Und K4 w vd ve cd ce z zd ze := by
  refine ⟨y, hy, {i, j}, insert_nonempty _ _, fun k hk => ?_, by rw [sum_pair ij]; exact h⟩
  rcases mem_insert.1 hk with h | h
  · rw [h]; exact a
  · rw [mem_singleton.1 h]; exact b

lemma und3 (hy : y ∈ K4) (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : z i < y i)
    (b : z j < y j) (c : z k < y k) (h : y i + y j + y k ≤ w {i, j, k}) :
    Und K4 w vd ve cd ce z zd ze := by
  refine ⟨y, hy, {i, j, k}, insert_nonempty _ _, fun l hl => ?_,
    Or.inl (by rw [sum_insert (by simp [ij, ik]), sum_pair jk, ← add_assoc]; exact h)⟩
  rcases mem_insert.1 hl with h | h
  · rw [h]; exact a
  rcases mem_insert.1 h with h | h
  · rw [h]; exact b
  · rw [mem_singleton.1 h]; exact c

end

/-- A surface point over `(X, Y)`, both at least `0`, when there is room `2 wd`. -/
lemma surfAny (H : Hyp p D0 wd φ α β)
    (pw : p.axv ≤ wd ∧ p.axy ≤ wd ∧ p.axu ≤ wd ∧ p.avy ≤ wd ∧ p.avu ≤ wd ∧ p.ayu ≤ wd)
    (hw : p.h1 ≤ wd ∧ p.h2 ≤ wd) {X Y : ℝ} (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (xy : p.axy ≤ X + Y)
    (room : 2 * wd ≤ p.q - X - Y) :
    ∃ y ∈ K p φ α β, y 0 = X ∧ y 2 = Y ∧ y 1 + y 3 = p.q - X - Y := by
  obtain ⟨pxv, pxy, pxu, pvy, pvu, pyu⟩ := pw
  have l : max (max (p.axu - X) (p.ayu - Y)) p.h2 ≤ wd :=
    max_le (max_le (by linarith) (by linarith)) hw.2
  have m : max (max (p.axv - X) (p.avy - Y)) p.h1 ≤ wd :=
    max_le (max_le (by linarith) (by linarith)) hw.1
  obtain ⟨u, _, _, _, mem⟩ := surfAt H X Y _ _ X0 Y0 xy rfl rfl (by linarith)
  exact ⟨_, mem, rfl, rfl, show p.q - X - Y - u + u = p.q - X - Y by ring⟩

/-- **Route N** (RULE §31 (1), (2)). -/
lemma underN (H : Hyp p D0 wd φ α β) (F : Ph D0 wd φ α β)
    (pw : p.axv ≤ wd ∧ p.axy ≤ wd ∧ p.axu ≤ wd ∧ p.avy ≤ wd ∧ p.avu ≤ wd ∧ p.ayu ≤ wd)
    (hw : p.h1 ≤ wd ∧ p.h2 ≤ wd) {c bb : ℝ} (qc : p.q = 1 - c) (c0 : 0 ≤ c)
    (n1 : bb ≤ 2 * wd) (n2 : 3 * c + 6 * wd < 1) (n3 : 3 * c + 4 * wd < 1 - bb)
    {vd ve : Finset (Fin 4) → ℝ} (dXY : 1 - bb ≤ vd {0, 2}) (dUV : 1 - bb ≤ vd {1, 3})
    {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i) {zd ze : ℝ} (ud : zd < c)
    (tot : z 0 + z 1 + z 2 + z 3 ≤ 1) :
    Und (K p φ α β) w vd ve c 0 z zd ze := by
  have G := H.g
  have h10 := G.h10
  have h20 := G.h20
  have om0 := G.wd0
  have wD := G.gwD
  have n00 := z0 0
  have n01 := z0 1
  have n02 := z0 2
  have n03 := z0 3
  have axy := pw.2.1
  by_cases c1 : z 0 + z 2 < p.q - 2 * wd
  · set S := (max p.axy (z 0 + z 2) + (p.q - 2 * wd)) / 2 with hS
    have m : max p.axy (z 0 + z 2) < p.q - 2 * wd := max_lt (by linarith) c1
    have m1 := le_max_left p.axy (z 0 + z 2)
    have m2 := le_max_right p.axy (z 0 + z 2)
    set t := (S - z 0 - z 2) / 2 with ht
    have t0 : 0 < t := by rw [ht, hS]; linarith
    have sum : z 0 + t + (z 2 + t) = S := by rw [ht]; ring
    obtain ⟨y, hy, e0, e2, _⟩ := surfAny H pw hw (show 0 ≤ z 0 + t by linarith)
      (show 0 ≤ z 2 + t by linarith) (by rw [sum, hS]; linarith)
      (by rw [hS] at sum; linarith)
    refine und2 hy 0 2 (by decide) (by rw [e0]; linarith) (by rw [e2]; linarith)
      (Or.inr (Or.inl ⟨ud, ?_⟩))
    rw [e0, e2, sum, hS]
    linarith
  rw [not_lt] at c1
  obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min ((1 - bb - 3 * c - 4 * wd) / 4)
      ((1 - 3 * c - 6 * wd) / 4) := exists_between (lt_min (by linarith) (by linarith))
  have t1 := lt_of_lt_of_le tb (min_le_left _ _)
  have t2 := lt_of_lt_of_le tb (min_le_right _ _)
  set u0 := max (z 3) p.h2 with hu0
  set v0 := max (z 1) p.h1 with hv0
  have a1 : z 3 ≤ u0 := le_max_left _ _
  have a2 : p.h2 ≤ u0 := le_max_right _ _
  have b1 : z 1 ≤ v0 := le_max_left _ _
  have b2 : p.h1 ≤ v0 := le_max_right _ _
  have uu : u0 ≤ c + 2 * wd := max_le (by linarith) (by linarith [hw.2])
  have vv : v0 ≤ c + 2 * wd := max_le (by linarith) (by linarith [hw.1])
  set u := max u0 (v0 - wd) + t with hu
  set v := max v0 (u0 - wd) + t with hv
  have c3 : u0 + t ≤ u := by rw [hu]; linarith [le_max_left u0 (v0 - wd)]
  have c4 : v0 + t ≤ v := by rw [hv]; linarith [le_max_left v0 (u0 - wd)]
  have c5 : u ≤ c + 2 * wd + t := by
    have : max u0 (v0 - wd) ≤ c + 2 * wd := max_le uu (by linarith)
    rw [hu]; linarith
  have c6 : v ≤ c + 2 * wd + t := by
    have : max v0 (u0 - wd) ≤ c + 2 * wd := max_le vv (by linarith)
    rw [hv]; linarith
  have d1 : u - v ≤ wd := by
    have : max u0 (v0 - wd) ≤ max v0 (u0 - wd) + wd :=
      max_le (by linarith [le_max_right v0 (u0 - wd)]) (by linarith [le_max_left v0 (u0 - wd)])
    rw [hu, hv]; linarith
  have d2 : -wd ≤ u - v := by
    have : max v0 (u0 - wd) ≤ max u0 (v0 - wd) + wd :=
      max_le (by linarith [le_max_right u0 (v0 - wd)]) (by linarith [le_max_left u0 (v0 - wd)])
    rw [hu, hv]; linarith
  set X := p.q / 2 - v with hX
  set Y := p.q / 2 - u with hY
  have Xw : wd < X := by rw [hX]; linarith
  have Yw : wd < Y := by rw [hY]; linarith
  have l : max (max (p.axu - X) (p.ayu - Y)) p.h2 = p.h2 :=
    max_eq_right (max_le (by linarith [pw.2.2.1]) (by linarith [pw.2.2.2.2.2]))
  have m : max (max (p.axv - X) (p.avy - Y)) p.h1 = p.h1 :=
    max_eq_right (max_le (by linarith [pw.1]) (by linarith [pw.2.2.2.1]))
  have R : p.q - X - Y = u + v := by rw [hX, hY]; ring
  have D : X - Y = u - v := by rw [hX, hY]; ring
  obtain ⟨e, he, _, _, mem⟩ := surfAt H X Y _ _ (by linarith) (by linarith) (by linarith) l.symm
    m.symm (by rw [R]; linarith)
  have eu : e = u := by
    have ph : φ (u - v) = u - v := by
      rw [F.mid _ (by linarith) (by linarith), clip, min_eq_left d1, max_eq_right d2]
    have half : (u + v + (u - v)) / 2 = u := by ring
    rw [he, R, D, ph, half, min_eq_left (by linarith), max_eq_right (by linarith)]
  have ev : p.q - X - Y - e = v := by rw [eu, R]; ring
  rw [ev, eu] at mem
  refine und2 mem 1 3 (by decide) (show z 1 < v by linarith) (show z 3 < u by linarith)
    (Or.inr (Or.inl ⟨ud, ?_⟩))
  show v + u + c ≤ vd {1, 3}
  linarith

/-- The hypotheses on the worths and the split in route O. -/
structure NumO (p : P) (D0 wd c cd bb m : ℝ) (vd ve : Finset (Fin 4) → ℝ) : Prop where
  pw : p.axv ≤ wd ∧ p.axy ≤ wd ∧ p.axu ≤ wd ∧ p.avy ≤ wd ∧ p.avu ≤ wd ∧ p.ayu ≤ wd
  pm : m ≤ p.axy
  hw : p.h1 ≤ wd ∧ p.h2 ≤ wd
  qc : p.q = 1 - c
  cd0 : 0 ≤ cd
  cdc : cd ≤ c
  cdm : cd < p.axy
  cdw : cd < wd
  cw : 2 * c + wd < D0
  c9 : c ≤ 9 / 100
  w8 : wd ≤ 2 / 25
  bb12 : bb ≤ 3 / 25
  d0 : m ≤ vd {0}
  d2 : m ≤ vd {2}
  d13 : 1 - bb ≤ vd {1, 3}
  d03 : 1 - bb ≤ vd {0, 3}
  d21 : 1 - bb ≤ vd {2, 1}
  e0 : m ≤ ve {0}
  e2 : m ≤ ve {2}
  e13 : 1 - bb ≤ ve {1, 3}
  e02 : ve {0, 2} ≤ 1 / 2
  pos : cd < c → p.axy + 2 * (c - cd) < ve {0, 2} ∧ 2 * (c - cd) < m ∧ c < 2 * m - 2 * (c - cd) ∧
    c - wd < m - (c - cd) ∧ bb ≤ cd + p.axy

lemma NumO.sg {c cd bb m : ℝ} {vd ve : Finset (Fin 4) → ℝ} (N : NumO p D0 wd c cd bb m vd ve) :
    NumO (sxy (suv p)) D0 wd c cd bb m (fun S => vd (S.image σ)) (fun S => ve (S.image σ)) := by
  have i0 : ({0} : Finset (Fin 4)).image σ = {2} := by decide
  have i2 : ({2} : Finset (Fin 4)).image σ = {0} := by decide
  have i13 : ({1, 3} : Finset (Fin 4)).image σ = {1, 3} := by decide
  have i03 : ({0, 3} : Finset (Fin 4)).image σ = {2, 1} := by decide
  have i21 : ({2, 1} : Finset (Fin 4)).image σ = {0, 3} := by decide
  have i02 : ({0, 2} : Finset (Fin 4)).image σ = {0, 2} := by decide
  obtain ⟨pxv, pxy, pxu, pvy, pvu, pyu⟩ := N.pw
  exact
    { pw := ⟨pyu, pxy, pvy, pxu, pvu, pxv⟩, pm := N.pm, hw := ⟨N.hw.2, N.hw.1⟩, qc := N.qc
      cd0 := N.cd0, cdc := N.cdc, cdm := N.cdm, cdw := N.cdw, cw := N.cw, c9 := N.c9
      w8 := N.w8, bb12 := N.bb12
      d0 := by simp only [i0]; exact N.d2
      d2 := by simp only [i2]; exact N.d0
      d13 := by simp only [i13]; exact N.d13
      d03 := by simp only [i03]; exact N.d21
      d21 := by simp only [i21]; exact N.d03
      e0 := by simp only [i0]; exact N.e2
      e2 := by simp only [i2]; exact N.e0
      e13 := by simp only [i13]; exact N.e13
      e02 := by simp only [i02]; exact N.e02
      pos := by simp only [i02]; exact N.pos }

/-- Transport of a dominator along `X ↔ Y`, `v ↔ u`. -/
lemma Und_sg {vd ve : Finset (Fin 4) → ℝ} {cd ce zd ze : ℝ} {z : Fin 4 → ℝ}
    (h : Und (K (sxy (suv p)) (fun t => -φ (-t)) (!β) (!α)) (fun S => w (S.image σ))
      (fun S => vd (S.image σ)) (fun S => ve (S.image σ)) cd ce (z ∘ σ) zd ze) :
    Und (K p φ α β) w vd ve cd ce z zd ze := by
  obtain ⟨y, hy, P, ne, lt, h⟩ := h
  have inj : Set.InjOn σ P := fun a _ b _ e => by
    have := congrArg σ e
    rwa [σσ, σσ] at this
  have s : ∑ j ∈ P.image σ, (y ∘ σ) j = ∑ j ∈ P, y j := by
    rw [sum_image inj]
    exact sum_congr rfl fun j _ => by simp only [Function.comp, σσ]
  refine ⟨y ∘ σ, K_sg hy, P.image σ, ne.image _, fun i hi => ?_, by rw [s]; exact h⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
  have := lt j hj
  show z (σ j) < y (σ (σ j))
  rw [σσ]; exact this

/-- What is left after T1, T1', T2, T3, with `z_u ≥ z_v`, `z_u > A`. -/
lemma mainO (W : Game p w) (H : Hyp p D0 wd φ α β) (F : Ph D0 wd φ α β) {c cd bb m : ℝ}
    {vd ve : Finset (Fin 4) → ℝ} (N : NumO p D0 wd c cd bb m vd ve) {z : Fin 4 → ℝ}
    (z0 : ∀ i, 0 ≤ z i) {zd ze : ℝ} (zd0 : 0 ≤ zd) (ze0 : 0 ≤ ze)
    (sum : zd + ze + (z 0 + z 1 + z 2 + z 3) = 1) (big : 1 - c ≤ z 0 + z 1 + z 2 + z 3)
    (und : zd < cd ∨ ze < c - cd) (s1 : p.axy ≤ z 0 + z 2)
    (s1' : ze < c - cd → ve {0, 2} - (c - cd) ≤ z 0 + z 2)
    (g : ze < c - cd → m - (c - cd) ≤ z 0 ∧ m - (c - cd) ≤ z 2)
    (le13 : z 1 ≤ z 3) (A3 : wd < z 3) :
    Und (K p φ α β) w vd ve cd (c - cd) z zd ze := by
  have G := H.g
  have h10 := G.h10
  have h20 := G.h20
  have om0 := G.wd0
  have wD := G.gwD
  have n00 := z0 0
  have n01 := z0 1
  have n02 := z0 2
  have n03 := z0 3
  have pw := N.pw
  have hw := N.hw
  have axy := pw.2.1
  have qc := N.qc
  have cd0 := N.cd0
  have cdc := N.cdc
  have cdm := N.cdm
  have cdw := N.cdw
  have cw := N.cw
  have c9 := N.c9
  have w8 := N.w8
  have bb12 := N.bb12
  have pm := N.pm
  have c0 : 0 ≤ c := cd0.trans cdc
  have wq : 2 * wd ≤ p.q := by linarith
  by_cases Dc : zd < cd
  · -- Case D
    set X0 := max (z 0) wd with hX0
    set Y0 := max (z 2) wd with hY0
    set Z := max (z 1) wd with hZ
    set B := max bb wd with hB
    have wB : wd ≤ B := le_max_right _ _
    have bB : bb ≤ B := le_max_left _ _
    have Bb : B ≤ 3 / 25 := max_le bb12 (by linarith)
    have x0 : wd ≤ X0 := le_max_right _ _
    have y0 : wd ≤ Y0 := le_max_right _ _
    have z1w : wd ≤ Z := le_max_right _ _
    -- the two points
    have viaXu : X0 + z 3 < p.q - B →
        z 3 < (p.q + (if D0 < X0 ∧ β = false then -wd else wd) - X0) / 2 →
        Und (K p φ α β) w vd ve cd (c - cd) z zd ze := by
      intro a b
      obtain ⟨y, hy, y0', y3, ys⟩ := xuPoint H F pw hw wq wB x0 A3.le a b
      refine und2 hy 0 3 (by decide) (lt_of_le_of_lt (le_max_left _ _) y0') y3
        (Or.inr (Or.inl ⟨Dc, ?_⟩))
      linarith [N.d03]
    have viaYv : Y0 + Z < p.q - B →
        Z < (p.q + (if D0 < Y0 ∧ α = true then -wd else wd) - Y0) / 2 →
        Und (K p φ α β) w vd ve cd (c - cd) z zd ze := by
      intro a b
      obtain ⟨y, hy, y2, y1, ys⟩ := yvPoint H F pw hw wq wB y0 z1w a b
      refine und2 hy 2 1 (by decide) (lt_of_le_of_lt (le_max_left _ _) y2)
        (lt_of_le_of_lt (le_max_left _ _) y1) (Or.inr (Or.inl ⟨Dc, ?_⟩))
      linarith [N.d21]
    have both : 2 * Z + Y0 + wd < p.q → Z < (p.q +
        (if D0 < Y0 ∧ α = true then -wd else wd) - Y0) / 2 := by
      intro h
      split_ifs <;> linarith
    have plain : ¬ D0 < Y0 → 2 * Z + Y0 < p.q + wd → Z < (p.q +
        (if D0 < Y0 ∧ α = true then -wd else wd) - Y0) / 2 := by
      intro h h'
      rw [if_neg fun k => h k.1]
      linarith
    by_cases al : p.q - B ≤ X0 + z 3
    · have X0z : X0 ≤ z 0 + wd := max_le (by linarith) (by linarith)
      have s12 : z 1 + z 2 ≤ c + B + wd := by linarith
      have Zz : Z ≤ z 1 + wd := max_le (by linarith) (by linarith)
      have Y0z : Y0 ≤ z 2 + wd := max_le (by linarith) (by linarith)
      refine viaYv (by linarith) (both ?_)
      linarith
    rw [not_le] at al
    by_cases be : z 3 < (p.q + (if D0 < X0 ∧ β = false then -wd else wd) - X0) / 2
    · exact viaXu al be
    rw [not_lt] at be
    have X0c : z 0 ≤ wd ∧ X0 = wd ∨ wd ≤ z 0 ∧ X0 = z 0 := by
      rcases le_total (z 0) wd with h | h
      · exact Or.inl ⟨h, max_eq_right h⟩
      · exact Or.inr ⟨h, max_eq_left h⟩
    have Y0c : z 2 ≤ wd ∧ Y0 = wd ∨ wd ≤ z 2 ∧ Y0 = z 2 := by
      rcases le_total (z 2) wd with h | h
      · exact Or.inl ⟨h, max_eq_right h⟩
      · exact Or.inr ⟨h, max_eq_left h⟩
    have Zc : z 1 ≤ wd ∧ Z = wd ∨ wd < z 1 ∧ Z = z 1 := by
      rcases le_or_gt (z 1) wd with h | h
      · exact Or.inl ⟨h, max_eq_right h⟩
      · exact Or.inr ⟨h, max_eq_left h.le⟩
    by_cases ph : D0 < X0 ∧ β = false
    · rw [if_pos ph] at be
      have X0z : X0 = z 0 := by
        rcases X0c with ⟨_, e⟩ | ⟨_, e⟩
        · linarith [ph.1]
        · exact e
      have X0D := ph.1
      have s12 : 2 * z 1 + 2 * z 2 ≤ p.q + 2 * c + wd - D0 := by linarith
      have Zz : Z ≤ z 1 + wd := max_le (by linarith) (by linarith)
      have Y0z : Y0 ≤ z 2 + wd := max_le (by linarith) (by linarith)
      have s : Y0 + Z < p.q - B := by linarith
      rcases Zc with ⟨_, eZ⟩ | ⟨z1b, eZ⟩
      · refine viaYv s (both ?_)
        have : Y0 ≤ (p.q + 2 * c + wd - D0) / 2 + wd := by linarith
        linarith
      by_cases yD : D0 < Y0
      · refine viaYv s (both ?_)
        rcases Y0c with ⟨_, e⟩ | ⟨_, e⟩
        · linarith
        · linarith
      · refine viaYv s (plain yD ?_)
        rcases Y0c with ⟨_, e⟩ | ⟨_, e⟩ <;> linarith
    · rw [if_neg ph] at be
      have X02 : X0 - 2 * z 0 ≤ wd := by
        rcases X0c with ⟨_, e⟩ | ⟨_, e⟩ <;> linarith
      have s12 : 2 * z 1 + 2 * z 2 ≤ p.q + 2 * (c - zd - ze) - wd + (X0 - 2 * z 0) := by
        linarith
      have s12' : 2 * z 1 + 2 * z 2 ≤ 1 + c := by linarith
      have Zz : Z ≤ z 1 + wd := max_le (by linarith) (by linarith)
      have Y0z : Y0 ≤ z 2 + wd := max_le (by linarith) (by linarith)
      have s : Y0 + Z < p.q - B := by linarith
      rcases Zc with ⟨_, eZ⟩ | ⟨z1b, eZ⟩
      · refine viaYv s (both ?_)
        have : Y0 ≤ (1 + c) / 2 + wd := by linarith
        linarith
      by_cases yD : D0 < Y0
      · have e : Y0 = z 2 := by
          rcases Y0c with ⟨_, e⟩ | ⟨_, e⟩
          · linarith
          · exact e
        refine viaYv s (both ?_)
        linarith
      refine viaYv s (plain yD ?_)
      -- it suffices that `X0 + Y0 - 2 (z_X + z_Y) < 2 (A - c + z_d + z_e)`
      have key : (X0 - 2 * z 0) + (Y0 - 2 * z 2) < 2 * (wd - c + zd + ze) := by
        by_cases ec : ze < c - cd
        · have cdlt : cd < c := by linarith
          obtain ⟨_, m2, m3, m4, _⟩ := N.pos cdlt
          obtain ⟨g0, g2⟩ := g ec
          have sc : c < z 0 + z 2 := by linarith
          rcases X0c with ⟨_, e⟩ | ⟨_, e⟩ <;> rcases Y0c with ⟨_, e'⟩ | ⟨_, e'⟩ <;>
            linarith
        · rw [not_lt] at ec
          have s2 : cd < z 0 + z 2 := lt_of_lt_of_le cdm s1
          rcases X0c with ⟨_, e⟩ | ⟨_, e⟩ <;> rcases Y0c with ⟨_, e'⟩ | ⟨_, e'⟩ <;>
            linarith
      linarith
  · -- Case E
    rw [not_lt] at Dc
    have ec : ze < c - cd := by
      rcases und with h | h
      · linarith
      · exact h
    have cdlt : cd < c := by linarith
    obtain ⟨m1, m2, m3, m4, m5⟩ := N.pos cdlt
    obtain ⟨g0, g2⟩ := g ec
    have s1e := s1' ec
    set E := c - zd - ze with hE
    have Ece : E ≤ c - cd := by rw [hE]; linarith
    have E0 : 0 ≤ E := by rw [hE]; linarith
    have sE : p.axy + E < z 0 + z 2 := by linarith
    by_cases z3q : z 3 < p.q / 2
    · set M := max (max (z 1) wd) (z 3 - wd) with hM
      have M1 : z 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have M2 : wd ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have M3 : z 3 - wd ≤ M := le_max_right _ _
      have M4 : M ≤ z 3 := max_le (max_le le13 A3.le) (by linarith)
      have Mq : M + z 3 < p.q - p.axy := by
        have k1 : z 1 + z 3 < p.q - p.axy := by
          rw [hE] at sE; linarith
        have k2 : wd + z 3 < p.q - p.axy := by linarith
        have k3 : z 3 - wd + z 3 < p.q - p.axy := by linarith
        rcases max_cases (max (z 1) wd) (z 3 - wd) with ⟨e, _⟩ | ⟨e, _⟩
        · rw [hM, e]
          rcases max_cases (z 1) wd with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] <;> assumption
        · rw [hM, e]; exact k3
      obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min ((p.q - p.axy - M - z 3) / 4)
          ((p.q / 2 - z 3) / 2) := exists_between (lt_min (by linarith) (by linarith))
      have t1 := lt_of_lt_of_le tb (min_le_left _ _)
      have t2 := lt_of_lt_of_le tb (min_le_right _ _)
      set r := M + t with hr
      set pp := z 3 + t with hpp
      set X := p.q / 2 - r with hX
      set Y := p.q / 2 - pp with hY
      have X0' : 0 ≤ X := by rw [hX, hr]; linarith
      have Y0' : 0 ≤ Y := by rw [hY, hpp]; linarith
      have xy : p.axy ≤ X + Y := by rw [hX, hY, hr, hpp]; linarith
      have l : max (max (p.axu - X) (p.ayu - Y)) p.h2 ≤ wd :=
        max_le (max_le (by linarith [pw.2.2.1]) (by linarith [pw.2.2.2.2.2])) hw.2
      have mm : max (max (p.axv - X) (p.avy - Y)) p.h1 ≤ wd :=
        max_le (max_le (by linarith [pw.1]) (by linarith [pw.2.2.2.1])) hw.1
      have R : p.q - X - Y = r + pp := by rw [hX, hY]; ring
      have D : X - Y = pp - r := by rw [hX, hY]; ring
      obtain ⟨e, he, _, _, mem⟩ := surfAt H X Y _ _ X0' Y0' xy rfl rfl
        (by rw [R, hr, hpp]; linarith)
      have d1 : pp - r ≤ wd := by rw [hpp, hr]; linarith
      have d2 : -wd ≤ pp - r := by rw [hpp, hr]; linarith
      have eu : e = pp := by
        have ph : φ (pp - r) = pp - r := by
          rw [F.mid _ (by linarith) (by linarith), clip, min_eq_left d1, max_eq_right d2]
        have half : (r + pp + (pp - r)) / 2 = pp := by ring
        rw [he, R, D, ph, half, min_eq_left (by rw [hr] at *; linarith),
          max_eq_right (by rw [hpp]; linarith)]
      have ev : p.q - X - Y - e = r := by rw [eu, R]; ring
      rw [ev, eu] at mem
      refine und2 mem 1 3 (by decide) (show z 1 < r by rw [hr]; linarith)
        (show z 3 < pp by rw [hpp]; linarith) (Or.inr (Or.inr ⟨ec, ?_⟩))
      show r + pp + (c - cd) ≤ ve {1, 3}
      rw [hr, hpp]
      linarith [N.e13]
    · rw [not_lt] at z3q
      set s := z 0 + z 2 with hs
      have z1b : z 1 + s ≤ p.q / 2 + E := by rw [hE, hs]; linarith
      have s0 : p.axy ≤ s := s1
      -- the slack of `v`
      have gap : 2 * E + |z 0 - z 2| < s ∨ (D0 < |z 0 - z 2| ∧ 2 * E + wd < s) := by
        by_cases c' : |z 0 - z 2| ≤ D0
        · left
          have : |z 0 - z 2| < s - 2 * E := by
            rw [abs_lt, hs]; constructor <;> linarith
          linarith
        · rw [not_le] at c'
          right
          refine ⟨c', ?_⟩
          have : |z 0 - z 2| ≤ s := by
            rw [abs_le, hs]; constructor <;> linarith
          linarith
      obtain ⟨t, t0, tb, tg⟩ : ∃ t, 0 < t ∧ t < (p.q / 2 - E - 2 * wd) / 4 ∧
          ((|z 0 - z 2| ≤ D0 → 2 * t < s - 2 * E - |z 0 - z 2|) ∧ 2 * t < s - 2 * E - wd ∨
           (|z 0 - z 2| ≤ D0 ∧ 2 * t < s - 2 * E - |z 0 - z 2|)) := by
        have B0 : 0 < (p.q / 2 - E - 2 * wd) / 4 := by linarith
        by_cases c' : |z 0 - z 2| ≤ D0
        · have : 2 * E + |z 0 - z 2| < s := by
            rcases gap with h | ⟨h, _⟩
            · exact h
            · linarith
          obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min ((p.q / 2 - E - 2 * wd) / 4)
              ((s - 2 * E - |z 0 - z 2|) / 4) := exists_between (lt_min B0 (by linarith))
          have t1 := lt_of_lt_of_le tb (min_le_left _ _)
          have t2 := lt_of_lt_of_le tb (min_le_right _ _)
          exact ⟨t, t0, t1, Or.inr ⟨c', by linarith⟩⟩
        · have : 2 * E + wd < s := by
            rcases gap with h | ⟨_, h⟩
            · rw [not_le] at c'
              have : |z 0 - z 2| ≤ s := by
                rw [abs_le, hs]; constructor <;> linarith
              linarith
            · exact h
          obtain ⟨t, t0, tb⟩ : ∃ t, 0 < t ∧ t < min ((p.q / 2 - E - 2 * wd) / 4)
              ((s - 2 * E - wd) / 4) := exists_between (lt_min B0 (by linarith))
          have t1 := lt_of_lt_of_le tb (min_le_left _ _)
          have t2 := lt_of_lt_of_le tb (min_le_right _ _)
          exact ⟨t, t0, t1, Or.inl ⟨fun h => absurd h c', by linarith⟩⟩
      set X := z 0 + t with hX
      set Y := z 2 + t with hY
      set R := p.q - X - Y with hR
      have Rs : R = p.q - s - 2 * t := by rw [hR, hX, hY, hs]; ring
      have sq : s ≤ p.q / 2 + E := by linarith
      have Rw : 2 * wd ≤ R := by linarith
      have l : max (max (p.axu - X) (p.ayu - Y)) p.h2 ≤ wd :=
        max_le (max_le (by rw [hX]; linarith [pw.2.2.1]) (by rw [hY]; linarith [pw.2.2.2.2.2]))
          hw.2
      have mm : max (max (p.axv - X) (p.avy - Y)) p.h1 ≤ wd :=
        max_le (max_le (by rw [hX]; linarith [pw.1]) (by rw [hY]; linarith [pw.2.2.2.1])) hw.1
      obtain ⟨u, hu, ul, _, mem⟩ := surfAt H X Y _ _ (by rw [hX]; linarith) (by rw [hY]; linarith)
        (by rw [hX, hY]; linarith) rfl rfl (by rw [← hR]; linarith)
      have D : X - Y = z 0 - z 2 := by rw [hX, hY]; ring
      have v1 : z 1 < R - u := by
        have a : z 1 < R - wd := by linarith
        have b : z 1 < (R - φ (z 0 - z 2)) / 2 := by
          have : φ (z 0 - z 2) < s - 2 * E - 2 * t := by
            rcases tg with ⟨k1, k2⟩ | ⟨k, k2⟩
            · have := (F.bd (z 0 - z 2)).2
              linarith
            · have l' := abs_le.1 k
              rw [F.mid _ l'.1 l'.2]
              have : clip wd (z 0 - z 2) ≤ |z 0 - z 2| := by
                refine max_le ?_ ((min_le_left _ _).trans (le_abs_self _))
                linarith [abs_nonneg (z 0 - z 2)]
              linarith
          linarith
        have : u < R - z 1 := by
          rw [hu, ← hR, D]
          refine max_lt (lt_of_le_of_lt l (by linarith)) (lt_of_le_of_lt (min_le_left _ _) ?_)
          linarith
        linarith
      refine und3 mem 0 1 2 (by decide) (by decide) (by decide) (show z 0 < X by rw [hX]; linarith)
        v1 (show z 2 < Y by rw [hY]; linarith) ?_
      rw [W.tu]
      show X + (R - u) + Y ≤ p.q - p.h2
      have : p.h2 ≤ u := (le_max_right _ _).trans ul
      rw [hR]; linarith

/-- **Route O** (Appendix S §3). -/
lemma underO (W : Game p w) (H : Hyp p D0 wd φ α β) (F : Ph D0 wd φ α β) {c cd bb m : ℝ}
    {vd ve : Finset (Fin 4) → ℝ} (N : NumO p D0 wd c cd bb m vd ve) {z : Fin 4 → ℝ}
    (z0 : ∀ i, 0 ≤ z i) {zd ze : ℝ} (zd0 : 0 ≤ zd) (ze0 : 0 ≤ ze)
    (sum : zd + ze + (z 0 + z 1 + z 2 + z 3) = 1) (big : 1 - c ≤ z 0 + z 1 + z 2 + z 3)
    (und : zd < cd ∨ ze < c - cd) : Und (K p φ α β) w vd ve cd (c - cd) z zd ze := by
  have G := H.g
  have h10 := G.h10
  have h20 := G.h20
  have om0 := G.wd0
  have wD := G.gwD
  have n00 := z0 0
  have n01 := z0 1
  have n02 := z0 2
  have n03 := z0 3
  have pw := N.pw
  have hw := N.hw
  have axy := pw.2.1
  have qc := N.qc
  have cd0 := N.cd0
  have cdc := N.cdc
  have cdw := N.cdw
  have c9 := N.c9
  have w8 := N.w8
  have bb12 := N.bb12
  have c0 : 0 ≤ c := cd0.trans cdc
  have q9 : 91 / 100 ≤ p.q := by linarith
  -- surface points over the pair `XY`
  have overXY : ∀ S : ℝ, p.axy ≤ S → z 0 + z 2 < S → S ≤ 1 / 2 → ∀ (P : ℝ → ℝ → Prop),
      (∀ a b : ℝ, a + b = S → P a b) → ∃ y ∈ K p φ α β, z 0 < y 0 ∧ z 2 < y 2 ∧ P (y 0) (y 2) := by
    intro S a b c' P hP
    set t := (S - z 0 - z 2) / 2 with ht
    have t0 : 0 < t := by rw [ht]; linarith
    have s : z 0 + t + (z 2 + t) = S := by rw [ht]; ring
    obtain ⟨y, hy, e0, e2, _⟩ := surfAny H pw hw (show 0 ≤ z 0 + t by linarith)
      (show 0 ≤ z 2 + t by linarith) (by rw [s]; exact a) (by linarith)
    exact ⟨y, hy, by rw [e0]; linarith, by rw [e2]; linarith, by rw [e0, e2]; exact hP _ _ s⟩
  by_cases t1 : z 0 + z 2 < p.axy
  · obtain ⟨y, hy, a, b, s⟩ := overXY p.axy le_rfl t1 (by linarith)
      (fun a b => a + b ≤ p.axy) (fun a b h => h.le)
    exact und2 hy 0 2 (by decide) a b (Or.inl (by rw [W.xy]; exact s))
  rw [not_lt] at t1
  by_cases t1' : ze < c - cd ∧ z 0 + z 2 < ve {0, 2} - (c - cd)
  · obtain ⟨ec, lt⟩ := t1'
    have cdlt : cd < c := by linarith
    obtain ⟨m1, _⟩ := N.pos cdlt
    set S := min (max p.axy (z 0 + z 2) + (ve {0, 2} - (c - cd) - max p.axy (z 0 + z 2)) / 2)
      (1 / 2) with hS
    have M : max p.axy (z 0 + z 2) < ve {0, 2} - (c - cd) := max_lt (by linarith) lt
    have M2 : max p.axy (z 0 + z 2) < 1 / 2 := by
      refine max_lt (by linarith) ?_
      by_contra h
      rw [not_lt] at h
      linarith [N.e02]
    have S1 : max p.axy (z 0 + z 2) < S := lt_min (by linarith) M2
    have S2 : S ≤ ve {0, 2} - (c - cd) := (min_le_left _ _).trans (by linarith)
    obtain ⟨y, hy, a, b, s⟩ := overXY S ((le_max_left _ _).trans S1.le)
      (lt_of_le_of_lt (le_max_right _ _) S1) (min_le_right _ _)
      (fun a b => a + b + (c - cd) ≤ ve {0, 2}) (fun a b h => by rw [h]; linarith)
    exact und2 hy 0 2 (by decide) a b (Or.inr (Or.inr ⟨ec, s⟩))
  -- `T2`: a single player of `XY` with a paid player
  have mm : p.axy ≤ 2 / 25 := by linarith
  have one : ∀ i : Fin 4, i = 0 ∨ i = 2 → ∀ ck : ℝ, 0 ≤ ck → z i < m - ck →
      ∃ y ∈ K p φ α β, z i < y i ∧ y i + ck ≤ m := by
    intro i hi ck ck0 lt
    have pm := N.pm
    set a := (z i + (m - ck)) / 2 with ha
    have ai : z i < a := by rw [ha]; linarith
    have av : a + ck ≤ m := by rw [ha]; linarith
    have a0 : 0 ≤ a := le_of_lt (lt_of_le_of_lt (z0 i) ai)
    rcases hi with rfl | rfl
    · obtain ⟨y, hy, e0, _, _⟩ := surfAny H pw hw a0 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
        (by linarith) (by linarith)
      exact ⟨y, hy, by rw [e0]; exact ai, by rw [e0]; exact av⟩
    · obtain ⟨y, hy, _, e2, _⟩ := surfAny H pw hw (show (0 : ℝ) ≤ 1 / 5 by norm_num) a0
        (by linarith) (by linarith)
      exact ⟨y, hy, by rw [e2]; exact ai, by rw [e2]; exact av⟩
  by_cases T2d : zd < cd ∧ (z 0 < m - cd ∨ z 2 < m - cd)
  · obtain ⟨dc, h | h⟩ := T2d
    · obtain ⟨y, hy, a, b⟩ := one 0 (Or.inl rfl) cd cd0 h
      exact und1 hy 0 a (Or.inr (Or.inl ⟨dc, b.trans N.d0⟩))
    · obtain ⟨y, hy, a, b⟩ := one 2 (Or.inr rfl) cd cd0 h
      exact und1 hy 2 a (Or.inr (Or.inl ⟨dc, b.trans N.d2⟩))
  by_cases T2e : ze < c - cd ∧ (z 0 < m - (c - cd) ∨ z 2 < m - (c - cd))
  · obtain ⟨ec, h | h⟩ := T2e
    · obtain ⟨y, hy, a, b⟩ := one 0 (Or.inl rfl) (c - cd) (by linarith) h
      exact und1 hy 0 a (Or.inr (Or.inr ⟨ec, b.trans N.e0⟩))
    · obtain ⟨y, hy, a, b⟩ := one 2 (Or.inr rfl) (c - cd) (by linarith) h
      exact und1 hy 2 a (Or.inr (Or.inr ⟨ec, b.trans N.e2⟩))
  -- `T3`
  by_cases t3 : z 1 ≤ wd ∧ z 3 ≤ wd
  · set s := wd + 1 / 100 with hs
    set X := p.q / 2 - s with hX
    have Xw : wd ≤ X := by rw [hX, hs]; linarith
    have l : max (max (p.axu - X) (p.ayu - X)) p.h2 ≤ wd :=
      max_le (max_le (by linarith [pw.2.2.1]) (by linarith [pw.2.2.2.2.2])) hw.2
    have m' : max (max (p.axv - X) (p.avy - X)) p.h1 ≤ wd :=
      max_le (max_le (by linarith [pw.1]) (by linarith [pw.2.2.2.1])) hw.1
    have R : p.q - X - X = s + s := by rw [hX]; ring
    obtain ⟨e, he, _, _, mem⟩ := surfAt H X X _ _ (by linarith) (by linarith)
      (by linarith) rfl rfl (by rw [R, hs]; linarith)
    have es : e = s := by
      have ph : φ 0 = 0 := by
        rw [F.mid 0 (by linarith) (by linarith), clip, min_eq_left om0.le,
          max_eq_right (by linarith)]
      have half : (s + s + 0) / 2 = s := by ring
      rw [he, R, sub_self, ph, half, min_eq_left (by rw [hs] at *; linarith),
        max_eq_right (by rw [hs]; linarith)]
    have ev : p.q - X - X - e = s := by rw [es, R]; ring
    rw [ev, es] at mem
    refine und2 mem 1 3 (by decide) (show z 1 < s by rw [hs]; linarith [t3.1])
      (show z 3 < s by rw [hs]; linarith [t3.2]) ?_
    rcases und with h | h
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      show s + s + cd ≤ vd {1, 3}
      rw [hs]; linarith [N.d13]
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      show s + s + (c - cd) ≤ ve {1, 3}
      rw [hs]; linarith [N.e13]
  have g : ze < c - cd → m - (c - cd) ≤ z 0 ∧ m - (c - cd) ≤ z 2 := fun ec =>
    ⟨not_lt.1 fun h => T2e ⟨ec, Or.inl h⟩, not_lt.1 fun h => T2e ⟨ec, Or.inr h⟩⟩
  have s1' : ze < c - cd → ve {0, 2} - (c - cd) ≤ z 0 + z 2 := fun ec =>
    not_lt.1 fun h => t1' ⟨ec, h⟩
  have A3 : wd < max (z 1) (z 3) := by
    by_contra h
    rw [not_lt] at h
    exact t3 ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  rcases le_total (z 1) (z 3) with le | le
  · rw [max_eq_right le] at A3
    exact mainO W H F N z0 zd0 ze0 sum big und t1 s1' g le A3
  · rw [max_eq_left le] at A3
    have i02 : ({0, 2} : Finset (Fin 4)).image σ = {0, 2} := by decide
    refine Und_sg (mainO (z := z ∘ σ) (game_xy (game_uv W) |> fun h => by
        have e : (fun S : Finset (Fin 4) => w ((S.image ρ).image τ)) = fun S => w (S.image σ) := by
          have i : ∀ S : Finset (Fin 4), (S.image ρ).image τ = S.image σ := by decide
          funext S; rw [i]
        exact e ▸ h) H.sg F.conj N.sg (fun i => z0 _) zd0 ze0 ?_ ?_ und ?_ ?_ ?_ le A3)
    · show zd + ze + (z 2 + z 3 + z 0 + z 1) = 1
      linarith
    · show 1 - c ≤ z 2 + z 3 + z 0 + z 1
      linarith
    · show p.axy ≤ z 2 + z 0
      linarith
    · intro ec
      show ve (({0, 2} : Finset (Fin 4)).image σ) - (c - cd) ≤ z 2 + z 0
      rw [i02]; linarith [s1' ec]
    · intro ec
      exact ⟨(g ec).2, (g ec).1⟩

end VNM.ThmK
