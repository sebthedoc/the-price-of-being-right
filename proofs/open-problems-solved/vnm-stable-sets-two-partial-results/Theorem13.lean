import TheoremU

/-!
TYPE13.md, frozen version 2 (sha256 e01f8a88…), section 5 (Theorem 13′).

Near-equal games of type 13 (every pair of players lies in exactly two strong triples), `d` and `e`
get `v {d,e} / 2` each, `W` is the set of Theorem D for the reduced game.  Assumed:
`0 < a ≤ 1/15`, `0 ≤ ε ≤ a/25`, `2a + 5ε < b ≤ 1/2 - a - 5ε`.  Only the pieces `Cset` and `Pset`
of the Theorem D set are used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Finset
open scoped Classical

namespace VNM.Type13

open VNM.Product VNM.Joining VNM.NearEqualAll VNM.LargeNear VNM.TheoremU

/-! ### The labelling of a design -/

/-- Labels `X V Y U` of the players other than `d`, `e`. -/
def lab (m : ℕ) (d e : Fin 6) : Bool :=
  let t : Fin 6 → Fin 6 → Fin 6 → Bool := fun i j k =>
    bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ))
  (List.finRange 6).any fun X => (X != d && X != e && t d e X) &&
    (List.finRange 6).any fun Y => (Y != d && Y != e && Y != X && t d e Y && !t d X Y) &&
      (List.finRange 6).any fun U =>
        (U != d && U != e && U != X && U != Y && !t d e U && t d X U && !t d Y U) &&
        (List.finRange 6).any fun V =>
          V != d && V != e && V != X && V != Y && V != U && !t d e V && t d Y V && t d U V &&
            !t d X V

set_option maxRecDepth 100000 in
lemma labels : ∀ m < 1024, isDesign m = true → ∀ d e : Fin 6, d ≠ e → lab m d e = true := by
  decide

variable {v : Finset (Fin 6) → ℝ} {a b ε : ℝ}

/-- The system of a game. -/
lemma system (h : Setting v a b ε) : ∃ m < 1024,
    ∀ S : Finset (Fin 6), S.card = 3 → (bit m (mask S) = true ↔ St v S) := by
  set f : Fin 10 → Bool := fun k => decide (St v (trip k)) with hf
  refine ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f, fun S k => ?_⟩
  set m := Nat.ofBits f with hm
  have tb : ∀ k : Fin 10, m.testBit k = f k := fun k => by
    rw [hm, Nat.testBit_ofBits, dif_pos k.2]
  have all : ∀ S : Finset (Fin 6), S.card = 3 → ∃ j : Fin 10, S = trip j ∨ S = (trip j)ᶜ := by
    decide
  have low : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)) = m.testBit j := by
    intro m j
    fin_cases j <;> rfl
  have high : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)ᶜ) = !m.testBit j := by
    intro m j
    fin_cases j <;> rfl
  obtain ⟨j, rfl | rfl⟩ := all S k
  · rw [low, tb, hf]; exact decide_eq_true_iff
  · rw [high, tb, hf, h.compl]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]

/-- What the labelling says about the game, for the outsider `d` paid. -/
structure Lab (v : Finset (Fin 6) → ℝ) (d e X V Y U : Fin 6) : Prop where
  ne : d ≠ e ∧ X ≠ V ∧ X ≠ Y ∧ X ≠ U ∧ V ≠ Y ∧ V ≠ U ∧ Y ≠ U
  out : X ≠ d ∧ X ≠ e ∧ V ≠ d ∧ V ≠ e ∧ Y ≠ d ∧ Y ≠ e ∧ U ≠ d ∧ U ≠ e
  eX : St v {d, e, X}
  eY : St v {d, e, Y}
  eU : ¬ St v {d, e, U}
  eV : ¬ St v {d, e, V}
  XU : St v {d, X, U}
  YV : St v {d, Y, V}
  UV : St v {d, U, V}
  XY : ¬ St v {d, X, Y}

lemma card3 {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ({i, j, k} : Finset (Fin 6)).card = 3 := by
  rw [card_insert_of_notMem (by simp [ij, ik]), card_pair jk]

lemma labelled (h : Setting v a b ε) (D : Design v) (d e : Fin 6) (de : d ≠ e) :
    ∃ X V Y U, Lab v d e X V Y U ∧ Lab v e d X U Y V := by
  obtain ⟨m, mlt, strong⟩ := system h
  have msk : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = true ↔ St v {i, j, k}) := by
    intro i j k ij ik jk
    have : mask {i, j, k} = 2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ) := by
      unfold mask
      rw [sum_insert (by simp [ij, ik]), sum_pair jk, add_assoc]
    rw [← this]
    exact strong _ (card3 ij ik jk)
  have msk' : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (bit m (2 ^ (i : ℕ) + 2 ^ (j : ℕ) + 2 ^ (k : ℕ)) = false ↔ ¬ St v {i, j, k}) := by
    intro i j k ij ik jk
    rw [← msk i j k ij ik jk, Bool.not_eq_true]
  have des : isDesign m = true := by
    unfold isDesign
    rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro j _
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    by_cases ij : i = j
    · exact Or.inl ij
    right
    rw [← D i j ij]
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
      msk i j t ij (Ne.symm ti) (Ne.symm tj)
  have L := labels m mlt des d e de
  unfold lab at L
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
    Bool.not_eq_true'] at L
  obtain ⟨X, ⟨⟨Xd, Xe⟩, beX⟩, Y, ⟨⟨⟨⟨Yd, Ye⟩, YX⟩, beY⟩, bXY⟩, U,
    ⟨⟨⟨⟨⟨⟨Ud, Ue⟩, UX⟩, UY⟩, beU⟩, bXU⟩, bYU⟩, V,
    ⟨⟨⟨⟨⟨⟨⟨⟨Vd, Ve⟩, VX⟩, VY⟩, VU⟩, beV⟩, bYV⟩, bUV⟩, bXV⟩⟩ := L
  have sXY := (msk' d X Y Xd.symm Yd.symm YX.symm).1 bXY
  have sYU := (msk' d Y U Yd.symm Ud.symm UY.symm).1 bYU
  have sXV := (msk' d X V Xd.symm Vd.symm VX.symm).1 bXV
  have sUV := (msk d U V Ud.symm Vd.symm VU.symm).1 bUV
  have neV : X ≠ V := VX.symm
  -- the triples through `e` are complements of triples through `d`
  have six : ∀ i : Fin 6, i = d ∨ i = e ∨ i = X ∨ i = V ∨ i = Y ∨ i = U := by
    have univ6 : (univ : Finset (Fin 6)) = {d, e, X, V, Y, U} := by
      refine (eq_univ_of_card _ ?_).symm
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_pair UY.symm]
      · rfl
      all_goals simp [de, Xd.symm, Xe.symm, Vd.symm, Ve.symm, Yd.symm, Ye.symm, Ud.symm, Ue.symm,
        VX.symm, VY, VU, YX.symm, UX.symm, UY.symm]
    intro i
    have := mem_univ i
    rw [univ6] at this
    simpa only [mem_insert, mem_singleton] using this
  have flip : ∀ i j k p q r : Fin 6, ({i, j, k} : Finset (Fin 6))ᶜ = {p, q, r} →
      ¬ St v {i, j, k} → St v {p, q, r} := fun i j k p q r c s => by
    rw [← c, h.compl]; exact s
  have flop : ∀ i j k p q r : Fin 6, ({i, j, k} : Finset (Fin 6))ᶜ = {p, q, r} →
      St v {i, j, k} → ¬ St v {p, q, r} := fun i j k p q r c s => by
    rw [← c, h.compl, not_not]; exact s
  have comp : ∀ i j k p q r : Fin 6, i ≠ j → i ≠ k → j ≠ k → p ≠ q → p ≠ r → q ≠ r →
      (i ≠ p ∧ i ≠ q ∧ i ≠ r ∧ j ≠ p ∧ j ≠ q ∧ j ≠ r ∧ k ≠ p ∧ k ≠ q ∧ k ≠ r) →
      ({i, j, k} : Finset (Fin 6))ᶜ = {p, q, r} := by
    intro i j k p q r ij ik jk pq pr qr hne
    refine (eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · rw [mem_compl]
      simp only [mem_insert, mem_singleton] at ht ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hne
      rcases ht with rfl | rfl | rfl
      · simp [Ne.symm h1, Ne.symm h4, Ne.symm h7]
      · simp [Ne.symm h2, Ne.symm h5, Ne.symm h8]
      · simp [Ne.symm h3, Ne.symm h6, Ne.symm h9]
    · rw [card_compl, card3 ij ik jk, card3 pq pr qr]; rfl
  have eXV : St v {e, X, V} := flip d Y U e X V (comp _ _ _ _ _ _ Yd.symm Ud.symm UY.symm
    Xe.symm Ve.symm neV ⟨de, Xd.symm, Vd.symm, Ye, YX, VY.symm, Ue, UX, VU.symm⟩) sYU
  have eYU : St v {e, Y, U} := flip d X V e Y U (comp _ _ _ _ _ _ Xd.symm Vd.symm neV
    Ye.symm Ue.symm UY.symm ⟨de, Yd.symm, Ud.symm, Xe, YX.symm, UX.symm, Ve, VY, VU⟩) sXV
  have eUV : St v {e, U, V} := flip d X Y e U V (comp _ _ _ _ _ _ Xd.symm Yd.symm YX.symm
    Ue.symm Ve.symm VU.symm ⟨de, Ud.symm, Vd.symm, Xe, UX.symm, neV, Ye, UY.symm, VY.symm⟩) sXY
  have eXY : ¬ St v {e, X, Y} := flop d U V e X Y (comp _ _ _ _ _ _ Ud.symm Vd.symm VU.symm
    Xe.symm Ye.symm YX.symm ⟨de, Xd.symm, Yd.symm, Ue, UX, UY, Ve, VX, VY⟩) sUV
  have peX := (msk d e X de Xd.symm Xe.symm).1 beX
  have peY := (msk d e Y de Yd.symm Ye.symm).1 beY
  have peU := (msk' d e U de Ud.symm Ue.symm).1 beU
  have peV := (msk' d e V de Vd.symm Ve.symm).1 beV
  have sw : ∀ t : Fin 6, ({e, d, t} : Finset (Fin 6)) = {d, e, t} := fun t => insert_comm _ _ _
  refine ⟨X, V, Y, U, ⟨⟨de, neV, YX.symm, UX.symm, VY, VU, UY.symm⟩,
    ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, peX, peY, peU, peV,
    (msk d X U Xd.symm Ud.symm UX.symm).1 bXU, (msk d Y V Yd.symm Vd.symm VY.symm).1 bYV,
    sUV, sXY⟩,
    ⟨⟨de.symm, UX.symm, YX.symm, neV, UY, VU.symm, VY.symm⟩,
    ⟨Xe, Xd, Ue, Ud, Ye, Yd, Ve, Vd⟩, by rw [sw]; exact peX, by rw [sw]; exact peY,
    by rw [sw]; exact peV, by rw [sw]; exact peU, eXV, eYU,
    by rw [show ({e, V, U} : Finset (Fin 6)) = {e, U, V} by rw [pair_comm]]; exact eUV, eXY⟩⟩

/-! ### The underpaid step -/

/-- The hypotheses on the numbers. -/
structure Num (v : Finset (Fin 6) → ℝ) (a b ε : ℝ) : Prop extends Setting v a b ε where
  a15 : a ≤ 1 / 15
  ε25 : ε ≤ a / 25
  b1 : 2 * a + 5 * ε < b
  b5 : b ≤ 1 / 2 - a - 5 * ε

/-- `T = N - {d,e}`. -/
abbrev Tde (d e : Fin 6) : Finset (Fin 6) := univ \ {d, e}

/-- The reduced game. -/
noncomputable abbrev red (v : Finset (Fin 6) → ℝ) (d e : Fin 6) : Finset (Tde d e) → ℝ :=
  VNM.Product.sub v (Tde d e) (VNM.TheoremU.pay v d e)

/-- A point of the two pieces of the Theorem D set that beats `z`. -/
def Beats (v : Finset (Fin 6) → ℝ) (d e δ : Fin 6) (z x : Tde d e → ℝ) : Prop :=
  (x ∈ VNM.FourD.Cset (red v d e) ∨ x ∈ VNM.FourD.Pset (red v d e)) ∧
  ∃ P : Finset (Tde d e), P.Nonempty ∧ (∀ t ∈ P, z t < x t) ∧
    (∑ t ∈ P, x t ≤ v (P.map (Function.Embedding.subtype _)) ∨
      v {d, e} / 2 + ∑ t ∈ P, x t ≤ v (insert δ (P.map (Function.Embedding.subtype _))))

/-- The four players of `T` with their labels, and all the bounds used. -/
structure Data (d e δ : Fin 6) (X V Y U : Tde d e) (a b ε p : ℝ) : Prop where
  ne : X ≠ V ∧ X ≠ Y ∧ X ≠ U ∧ V ≠ Y ∧ V ≠ U ∧ Y ≠ U
  pdef : v {d, e} = p
  pl : a - ε ≤ p
  pu : p ≤ a + ε
  m : ∀ t : Tde d e, VNM.FourD.m (red v d e) t = v {d, e, t.1} - p
  mX : 1 - b - ε - p ≤ v {d, e, X.1} - p ∧ v {d, e, X.1} - p ≤ 1 - b + ε - p
  mY : 1 - b - ε - p ≤ v {d, e, Y.1} - p ∧ v {d, e, Y.1} - p ≤ 1 - b + ε - p
  mU : b - ε - p ≤ v {d, e, U.1} - p ∧ v {d, e, U.1} - p ≤ b + ε - p
  mV : b - ε - p ≤ v {d, e, V.1} - p ∧ v {d, e, V.1} - p ≤ b + ε - p
  tot : red v d e univ = 1 - p
  w2 : ∀ s t : Tde d e, s ≠ t → red v d e {s, t} = v {s.1, t.1}
  pr : ∀ s t : Tde d e, s ≠ t → a - ε ≤ v {s.1, t.1} ∧ v {s.1, t.1} ≤ a + ε
  dj : ∀ t : Tde d e, a - ε ≤ v {δ, t.1}
  XY : b - ε ≤ v {δ, X.1, Y.1} ∧ v {δ, X.1, Y.1} ≤ b + ε
  XU : 1 - b - ε ≤ v {δ, X.1, U.1}
  YV : 1 - b - ε ≤ v {δ, Y.1, V.1}
  UV : 1 - b - ε ≤ v {δ, U.1, V.1} ∧ v {δ, U.1, V.1} ≤ 1 - b + ε
  XVY : 1 - a - ε ≤ v (insert δ ({X.1, V.1, Y.1} : Finset (Fin 6)))
  XVY0 : v {X.1, V.1, Y.1} = 1 - v {d, e, U.1}
  sum : ∀ f : Tde d e → ℝ, ∑ t, f t = f X + f V + f Y + f U

variable {d e δ : Fin 6} {X V Y U : Tde d e} {p : ℝ}

/-- A vector with prescribed values on the four players. -/
lemma vec (D : Data (v := v) d e δ X V Y U a b ε p) (xX xV xY xU : ℝ) :
    ∃ x : Tde d e → ℝ, x X = xX ∧ x V = xV ∧ x Y = xY ∧ x U = xU := by
  obtain ⟨XV, XY, XU, VY, VU, YU⟩ := D.ne
  exact ⟨fun t => if t = X then xX else if t = V then xV else if t = Y then xY else xU,
    by simp, by simp [XV.symm], by simp [XY.symm, VY.symm], by simp [XU.symm, VU.symm, YU.symm]⟩

lemma cases4 (D : Data (v := v) d e δ X V Y U a b ε p) (t : Tde d e) :
    t = X ∨ t = V ∨ t = Y ∨ t = U := by
  by_contra c
  simp only [not_or] at c
  have := D.sum fun s => if s = t then 1 else 0
  simp [Ne.symm c.1, Ne.symm c.2.1, Ne.symm c.2.2.1, Ne.symm c.2.2.2] at this

/-- Membership in the core piece. -/
lemma inC (D : Data (v := v) d e δ X V Y U a b ε p) (x : Tde d e → ℝ)
    (x0 : 0 ≤ x X ∧ 0 ≤ x V ∧ 0 ≤ x Y ∧ 0 ≤ x U)
    (tot : x X + x V + x Y + x U = 1 - p)
    (le : x X ≤ v {d, e, X.1} - p ∧ x V ≤ v {d, e, V.1} - p ∧ x Y ≤ v {d, e, Y.1} - p ∧
      x U ≤ v {d, e, U.1} - p)
    (XV : v {X.1, V.1} ≤ x X + x V) (XY : v {X.1, Y.1} ≤ x X + x Y)
    (XU : v {X.1, U.1} ≤ x X + x U) (VY : v {V.1, Y.1} ≤ x V + x Y)
    (VU : v {V.1, U.1} ≤ x V + x U) (YU : v {Y.1, U.1} ≤ x Y + x U) :
    x ∈ VNM.FourD.Cset (red v d e) := by
  obtain ⟨nXV, nXY, nXU, nVY, nVU, nYU⟩ := D.ne
  have swap : ∀ s t : Tde d e, v {t.1, s.1} = v {s.1, t.1} := fun s t => by rw [pair_comm]
  refine ⟨⟨fun t => ?_, by rw [D.sum, D.tot]; exact tot⟩, fun t => ?_, fun s t st => ?_⟩
  · rcases cases4 D t with h | h | h | h <;> rw [h]
    exacts [x0.1, x0.2.1, x0.2.2.1, x0.2.2.2]
  · rw [D.m]
    rcases cases4 D t with h | h | h | h <;> rw [h]
    exacts [le.1, le.2.1, le.2.2.1, le.2.2.2]
  · rw [D.w2 s t st]
    rcases cases4 D s with h | h | h | h <;> rcases cases4 D t with h' | h' | h' | h' <;>
      rw [h, h'] <;>
      first
        | exact absurd (h.trans h'.symm) st
        | assumption
        | (rw [swap]; linarith)

/-- Membership in the piece `Π_{XY}`. -/
lemma inP (D : Data (v := v) d e δ X V Y U a b ε p) (x : Tde d e → ℝ) (β : ℝ)
    (x0 : 0 ≤ x X ∧ 0 ≤ x V ∧ 0 ≤ x Y ∧ 0 ≤ x U)
    (tot : x X + x V + x Y + x U = 1 - p) (β0 : 0 ≤ β)
    (xU : x U = v {d, e, U.1} - p + β) (xV : x V = v {d, e, V.1} - p + β)
    (lX : x X ≤ v {d, e, X.1} - p) (lY : x Y ≤ v {d, e, Y.1} - p)
    (XY : v {X.1, Y.1} ≤ x X + x Y) : x ∈ VNM.FourD.Pset (red v d e) := by
  obtain ⟨nXV, nXY, nXU, nVY, nVU, nYU⟩ := D.ne
  refine ⟨⟨fun t => ?_, by rw [D.sum, D.tot]; exact tot⟩, U, V, X, Y, nVU.symm, nXU.symm,
    nYU.symm, nXV.symm, nVY, nXY, ?_, ?_, ?_, ?_, ?_⟩
  · rcases cases4 D t with h | h | h | h <;> rw [h]
    exacts [x0.1, x0.2.1, x0.2.2.1, x0.2.2.2]
  · rw [D.m, D.m, xU, xV]; ring
  · rw [D.m, xU]; linarith
  · rw [D.m]; exact lX
  · rw [D.m]; exact lY
  · rw [D.w2 X Y nXY]; exact XY

/-- Domination through two players of `T` and `δ`. -/
lemma two {z x : Tde d e → ℝ} (D : Data (v := v) d e δ X V Y U a b ε p)
    (mem : x ∈ VNM.FourD.Cset (red v d e) ∨ x ∈ VNM.FourD.Pset (red v d e))
    (j k : Tde d e) (jk : j ≠ k) (a1 : z j < x j) (a2 : z k < x k)
    (le : p / 2 + (x j + x k) ≤ v {δ, j.1, k.1}) : Beats v d e δ z x := by
  refine ⟨mem, {j, k}, insert_nonempty _ _, fun t ht => ?_, Or.inr ?_⟩
  · rcases mem_insert.1 ht with h | ht
    · rw [h]; exact a1
    · rw [mem_singleton.1 ht]; exact a2
  · rw [sum_pair jk, map_insert, map_singleton, D.pdef]
    exact le

set_option maxHeartbeats 8000000 in
/-- The proof of section 5, with `u, v` named so that `β_U ≥ β_V`. -/
lemma ordered (N : Num v a b ε) (D : Data (v := v) d e δ X V Y U a b ε p) (z : Tde d e → ℝ)
    (z1 : ∀ t : Tde d e, v {δ, t.1} - p / 2 ≤ z t)
    (z2 : v {δ, X.1, Y.1} - p / 2 ≤ z X + z Y) (zs : z X + z V + z Y + z U ≤ 1 - p / 2)
    (ord : z V - (v {d, e, V.1} - p) ≤ z U - (v {d, e, U.1} - p)) :
    ∃ x, Beats v d e δ z x := by
  have a0 := N.a0
  have a15 := N.a15
  have ε25 := N.ε25
  have ε0 : 0 ≤ ε := N.toSetting.ε0
  have b1 := N.b1
  have b5 := N.b5
  obtain ⟨nXV, nXY, nXU, nVY, nVU, nYU⟩ := D.ne
  have pl := D.pl
  have pu := D.pu
  have mX := D.mX
  have mY := D.mY
  have mU := D.mU
  have mV := D.mV
  have pXV := D.pr X V nXV
  have pXY := D.pr X Y nXY
  have pXU := D.pr X U nXU
  have pVY := D.pr V Y nVY
  have pVU := D.pr V U nVU
  have pYU := D.pr Y U nYU
  have zX : a / 2 - 3 * ε / 2 ≤ z X := by linarith [z1 X, D.dj X]
  have zV : a / 2 - 3 * ε / 2 ≤ z V := by linarith [z1 V, D.dj V]
  have zY : a / 2 - 3 * ε / 2 ≤ z Y := by linarith [z1 Y, D.dj Y]
  have zU : a / 2 - 3 * ε / 2 ≤ z U := by linarith [z1 U, D.dj U]
  have HXY := D.XY
  have HXU := D.XU
  have HYV := D.YV
  have HUV := D.UV
  -- the common small margin
  obtain ⟨g, g0, g1, g2⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ a / 100 ∧ g ≤ (b - 2 * a - 5 * ε) / 4 :=
    ⟨min (a / 100) ((b - 2 * a - 5 * ε) / 4), lt_min (by linarith) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  set mx := v {d, e, X.1} - p with hmx
  set mv := v {d, e, V.1} - p with hmv
  set my := v {d, e, Y.1} - p with hmy
  set mu := v {d, e, U.1} - p with hmu
  -- A
  by_cases A : z U - mu < (v {δ, U.1, V.1} - p / 2 - mu - mv) / 2
  · set K := (v {δ, U.1, V.1} - p / 2 - mu - mv) / 2 with hK
    obtain ⟨x, xX, xV, xY, xU⟩ := vec D ((1 - p - mu - mv - 2 * K) / 2) (mv + K)
      ((1 - p - mu - mv - 2 * K) / 2) (mu + K)
    have tot : x X + x V + x Y + x U = 1 - p := by rw [xX, xV, xY, xU]; ring
    have x0 : 0 ≤ x X ∧ 0 ≤ x V ∧ 0 ≤ x Y ∧ 0 ≤ x U := by
      rw [xX, xV, xY, xU, hK]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have pXY' : v {X.1, Y.1} ≤ x X + x Y := by rw [xX, xY, hK]; linarith
    have mem : x ∈ VNM.FourD.Cset (red v d e) ∨ x ∈ VNM.FourD.Pset (red v d e) := by
      have lX : x X ≤ mx := by rw [xX, hK]; linarith
      have lY : x Y ≤ my := by rw [xY, hK]; linarith
      by_cases K0 : 0 ≤ K
      · exact Or.inr (inP D x K x0 tot K0 xU xV lX lY pXY')
      · rw [not_le] at K0
        have big : a + ε ≤ x U ∧ a + ε ≤ x V := by
          rw [xU, xV, hK]; constructor <;> linarith
        refine Or.inl (inC D x x0 tot ⟨lX, by rw [xV]; linarith, lY, by rw [xU]; linarith⟩
          (by linarith [x0.1, big.2]) pXY' (by linarith [x0.1, big.1])
          (by linarith [x0.2.2.1, big.2]) (by linarith [big.1, x0.2.1])
          (by linarith [x0.2.2.1, big.1]))
    refine ⟨x, two D mem U V nVU.symm (by rw [xU]; linarith) (by rw [xV]; linarith) ?_⟩
    rw [xU, xV, hK]; linarith
  rw [not_lt] at A
  have zUM : (v {δ, U.1, V.1} - p / 2 + mu - mv) / 2 ≤ z U := by linarith
  by_cases B : z V < mv
  · -- B1
    by_cases cX : z X < mx
    swap
    · -- B1.2
      rw [not_lt] at cX
      have cY : z Y < my := by linarith
      obtain ⟨γ, γ0, γg, γV, γY⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ g ∧ z V + γ ≤ mv ∧ z Y + γ ≤ my := by
        refine ⟨min g (min (mv - z V) (my - z Y)),
          lt_min g0 (lt_min (by linarith) (by linarith)), min_le_left _ _, ?_, ?_⟩
        · have := (min_le_right g _).trans (min_le_left (mv - z V) (my - z Y))
          linarith
        · have := (min_le_right g _).trans (min_le_right (mv - z V) (my - z Y))
          linarith
      obtain ⟨xv, hxv⟩ : ∃ r, r = max (z V) ((a + ε) / 2) + γ := ⟨_, rfl⟩
      obtain ⟨xy, hxy⟩ : ∃ r,
          r = max (max (z Y) ((a + ε) / 2)) (1 - p - mu - mx - xv) + γ := ⟨_, rfl⟩
      have v1 : z V + γ ≤ xv := by rw [hxv]; linarith [le_max_left (z V) ((a + ε) / 2)]
      have v2 : (a + ε) / 2 ≤ xv := by rw [hxv]; linarith [le_max_right (z V) ((a + ε) / 2)]
      have v3 : xv ≤ mv := by
        rcases max_cases (z V) ((a + ε) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hxv, h] <;> linarith
      have y1 : z Y + γ ≤ xy := by
        rw [hxy]
        linarith [le_max_left (z Y) ((a + ε) / 2),
          le_max_left (max (z Y) ((a + ε) / 2)) (1 - p - mu - mx - xv)]
      have y2 : (a + ε) / 2 ≤ xy := by
        rw [hxy]
        linarith [le_max_right (z Y) ((a + ε) / 2),
          le_max_left (max (z Y) ((a + ε) / 2)) (1 - p - mu - mx - xv)]
      have y3 : 1 - p - mu - mx - xv ≤ xy := by
        rw [hxy]; linarith [le_max_right (max (z Y) ((a + ε) / 2)) (1 - p - mu - mx - xv)]
      have y4 : xy ≤ my ∧ xv + xy ≤ 1 / 3 := by
        rcases max_cases (max (z Y) ((a + ε) / 2)) (1 - p - mu - mx - xv) with ⟨h, -⟩ | ⟨h, -⟩ <;>
        rcases max_cases (z Y) ((a + ε) / 2) with ⟨h', -⟩ | ⟨h', -⟩ <;>
        rcases max_cases (z V) ((a + ε) / 2) with ⟨h'', -⟩ | ⟨h'', -⟩ <;>
        rw [h''] at hxv <;> rw [h'] at h hxy <;> rw [h] at hxy <;>
        constructor <;> linarith
      obtain ⟨x, xX, xV, xY, xU⟩ := vec D (1 - p - mu - xv - xy) xv xy mu
      have x1 : a + ε ≤ x X := by rw [xX]; linarith [y4.2]
      have x2 : a + ε ≤ x U := by rw [xU]; linarith
      have tot : x X + x V + x Y + x U = 1 - p := by rw [xX, xV, xY, xU]; ring
      have mem := inC D x ⟨by linarith, by rw [xV]; linarith, by rw [xY]; linarith, by linarith⟩
        tot ⟨by rw [xX]; linarith, by rw [xV]; exact v3, by rw [xY]; exact y4.1, by rw [xU]⟩
        (by rw [xV]; linarith) (by rw [xY]; linarith) (by linarith)
        (by rw [xV, xY]; linarith) (by rw [xV]; linarith) (by rw [xY]; linarith)
      refine ⟨x, two D (Or.inl mem) Y V nVY.symm (by rw [xY]; linarith) (by rw [xV]; linarith) ?_⟩
      rw [xY, xV]; linarith [y4.2]
    by_cases cY : z Y < my
    · -- B1.1
      obtain ⟨γ, γ0, γg, γX, γV, γY⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ g ∧ z X + γ ≤ mx ∧
          z V + γ ≤ mv ∧ z Y + γ ≤ my := by
        refine ⟨min g (min (mx - z X) (min (mv - z V) (my - z Y))),
          lt_min g0 (lt_min (by linarith) (lt_min (by linarith) (by linarith))),
          min_le_left _ _, ?_, ?_, ?_⟩
        · have := (min_le_right g _).trans (min_le_left (mx - z X) (min (mv - z V) (my - z Y)))
          linarith
        · have := (min_le_right g _).trans ((min_le_right (mx - z X) _).trans
            (min_le_left (mv - z V) (my - z Y)))
          linarith
        · have := (min_le_right g _).trans ((min_le_right (mx - z X) _).trans
            (min_le_right (mv - z V) (my - z Y)))
          linarith
      have fl : ∀ (r c : ℝ), a / 2 - 3 * ε / 2 ≤ r → r + γ ≤ c → (a + ε) / 2 + γ ≤ c →
          r + γ ≤ max r ((a + ε) / 2) + γ ∧ (a + ε) / 2 ≤ max r ((a + ε) / 2) + γ ∧
            max r ((a + ε) / 2) + γ ≤ c ∧ max r ((a + ε) / 2) + γ ≤ r + 2 * ε + γ := by
        intro r c h1 h2 h3
        rcases max_cases r ((a + ε) / 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have X' := fl (z X) mx zX γX (by linarith)
      have V' := fl (z V) mv zV γV (by linarith)
      have Y' := fl (z Y) my zY γY (by linarith)
      set fx := max (z X) ((a + ε) / 2) + γ with hfx
      set fv := max (z V) ((a + ε) / 2) + γ with hfv
      set fy := max (z Y) ((a + ε) / 2) + γ with hfy
      set s1 := max (1 - p - mu) (fx + fv + fy) with hs1
      have s1a : 1 - p - mu ≤ s1 := le_max_left _ _
      have s1b : fx + fv + fy ≤ s1 := le_max_right _ _
      have fs : fx + fv + fy + 3 * γ ≤ 1 - 3 * a / 2 - 3 * ε / 2 ∧
          fx + fv + fy ≤ 1 - p - (a + ε) := by
        constructor <;> linarith [X'.2.2.2, V'.2.2.2, Y'.2.2.2]
      have s1c : s1 ≤ 1 - p - (a + ε) := max_le (by linarith) fs.2
      have s1d : s1 ≤ mx + mv + my := max_le (by linarith) (by linarith [X'.2.2.1, V'.2.2.1,
        Y'.2.2.1])
      obtain ⟨y, yb, ys⟩ := VNM.Large.fill (univ : Finset (Fin 3)) ![fx, fv, fy] ![mx, mv, my]
        (fun i _ => by fin_cases i <;> [exact X'.2.2.1; exact V'.2.2.1; exact Y'.2.2.1]) s1
        (by rw [Fin.sum_univ_three]; exact s1b) (by rw [Fin.sum_univ_three]; exact s1d)
      have y0 := yb 0 (mem_univ _)
      have y1 := yb 1 (mem_univ _)
      have y2 := yb 2 (mem_univ _)
      rw [Fin.sum_univ_three] at ys
      change fx ≤ y 0 ∧ y 0 ≤ mx at y0
      change fv ≤ y 1 ∧ y 1 ≤ mv at y1
      change fy ≤ y 2 ∧ y 2 ≤ my at y2
      obtain ⟨x, xX, xV, xY, xU⟩ := vec D (y 0) (y 1) (y 2) (1 - p - s1)
      have x1 : a + ε ≤ x U := by rw [xU]; linarith
      have tot : x X + x V + x Y + x U = 1 - p := by rw [xX, xV, xY, xU]; linarith
      have mem := inC D x ⟨by rw [xX]; linarith [X'.2.1, y0.1], by rw [xV]; linarith [V'.2.1, y1.1],
          by rw [xY]; linarith [Y'.2.1, y2.1], by linarith⟩ tot
        ⟨by rw [xX]; exact y0.2, by rw [xV]; exact y1.2, by rw [xY]; exact y2.2,
          by rw [xU]; linarith⟩
        (by rw [xX, xV]; linarith [X'.2.1, V'.2.1, y0.1, y1.1])
        (by rw [xX, xY]; linarith [X'.2.1, Y'.2.1, y0.1, y2.1])
        (by rw [xX]; linarith [X'.2.1, y0.1])
        (by rw [xV, xY]; linarith [V'.2.1, Y'.2.1, y1.1, y2.1])
        (by rw [xV]; linarith [V'.2.1, y1.1]) (by rw [xY]; linarith [Y'.2.1, y2.1])
      -- domination on `{X,V,Y}`
      have c3 : ({X, V, Y} : Finset (Tde d e)).card = 3 := by
        rw [card_insert_of_notMem (by simp [nXV, nXY]), card_pair nVY]
      have img : ({X, V, Y} : Finset (Tde d e)).map (Function.Embedding.subtype _) =
          {X.1, V.1, Y.1} := by
        rw [map_insert, map_insert, map_singleton]; rfl
      have sx : ∑ t ∈ ({X, V, Y} : Finset (Tde d e)), x t = s1 := by
        rw [sum_insert (by simp [nXV, nXY]), sum_pair nVY, xX, xV, xY]; linarith
      refine ⟨x, Or.inl mem, {X, V, Y}, insert_nonempty _ _, fun t ht => ?_, ?_⟩
      · simp only [mem_insert, mem_singleton] at ht
        rcases ht with h | h | h <;> rw [h]
        · rw [xX]; linarith [X'.1, y0.1]
        · rw [xV]; linarith [V'.1, y1.1]
        · rw [xY]; linarith [Y'.1, y2.1]
      · rw [sx, img, D.pdef]
        have := D.XVY
        have := D.XVY0
        rcases max_cases (1 - p - mu) (fx + fv + fy) with ⟨h, -⟩ | ⟨h, -⟩
        · left; rw [hs1, h]; linarith
        · right; rw [hs1, h]; linarith [fs.1]
    rw [not_lt] at cY
    by_cases cU : z U < mu
    · -- B1.3
      obtain ⟨γ, γ0, γg, γU, γV⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ g ∧ z U + γ ≤ mu ∧ z V + γ ≤ mv := by
        refine ⟨min g (min (mu - z U) (mv - z V)),
          lt_min g0 (lt_min (by linarith) (by linarith)), min_le_left _ _, ?_, ?_⟩
        · have := (min_le_right g _).trans (min_le_left (mu - z U) (mv - z V))
          linarith
        · have := (min_le_right g _).trans (min_le_right (mu - z U) (mv - z V))
          linarith
      have fl : ∀ (r c : ℝ), a / 2 - 3 * ε / 2 ≤ r → r + γ ≤ c → (a + ε) / 2 + γ ≤ c →
          r + γ ≤ max r ((a + ε) / 2) + γ ∧ (a + ε) / 2 ≤ max r ((a + ε) / 2) + γ ∧
            max r ((a + ε) / 2) + γ ≤ c ∧ max r ((a + ε) / 2) + γ ≤ r + 2 * ε + γ := by
        intro r c h1 h2 h3
        rcases max_cases r ((a + ε) / 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have U' := fl (z U) mu zU γU (by linarith)
      have V' := fl (z V) mv zV γV (by linarith)
      set fu := max (z U) ((a + ε) / 2) + γ with hfu
      set fv := max (z V) ((a + ε) / 2) + γ with hfv
      have suv : fu + fv ≤ b + a / 2 + 13 * ε / 2 + 2 * γ := by
        linarith [U'.2.2.2, V'.2.2.2]
      obtain ⟨x, xX, xV, xY, xU⟩ := vec D ((1 - p - fu - fv) / 2) fv ((1 - p - fu - fv) / 2) fu
      have x1 : a + ε ≤ x X ∧ a + ε ≤ x Y := by rw [xX, xY]; constructor <;> linarith
      have tot : x X + x V + x Y + x U = 1 - p := by rw [xX, xV, xY, xU]; ring
      have mem := inC D x ⟨by linarith, by rw [xV]; linarith [V'.2.1], by linarith,
          by rw [xU]; linarith [U'.2.1]⟩ tot
        ⟨by rw [xX]; linarith [U'.2.1, V'.2.1], by rw [xV]; exact V'.2.2.1,
          by rw [xY]; linarith [U'.2.1, V'.2.1], by rw [xU]; exact U'.2.2.1⟩
        (by rw [xV]; linarith [V'.2.1]) (by linarith) (by rw [xU]; linarith [U'.2.1])
        (by rw [xV]; linarith [V'.2.1]) (by rw [xV, xU]; linarith [U'.2.1, V'.2.1])
        (by rw [xU]; linarith [U'.2.1])
      refine ⟨x, two D (Or.inl mem) U V nVU.symm (by rw [xU]; linarith [U'.1])
        (by rw [xV]; linarith [V'.1]) ?_⟩
      rw [xU, xV]; linarith
    · -- B1.4
      rw [not_lt] at cU
      obtain ⟨γ, γ0, γg, γX⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ g ∧ z X + γ ≤ mx := by
        refine ⟨min g (mx - z X), lt_min g0 (by linarith), min_le_left _ _, ?_⟩
        have := min_le_right g (mx - z X)
        linarith
      obtain ⟨β, hβ⟩ : ∃ β, β = z U - mu + γ := ⟨_, rfl⟩
      obtain ⟨Dv, hD⟩ : ∃ r, r = 1 - p - mu - mv - 2 * β := ⟨_, rfl⟩
      have D1 : a + ε ≤ Dv := by rw [hD, hβ]; linarith
      have D2 : z X + γ < Dv := by rw [hD, hβ]; linarith
      have D3 : Dv ≤ b + ε := by rw [hD, hβ]; linarith
      obtain ⟨x, xX, xV, xY, xU⟩ := vec D (z X + γ) (mv + β) (Dv - (z X + γ)) (mu + β)
      have β0 : 0 ≤ β := by rw [hβ]; linarith
      have tot : x X + x V + x Y + x U = 1 - p := by rw [xX, xV, xY, xU, hD]; ring
      have mem := inP D x β ⟨by rw [xX]; linarith, by rw [xV]; linarith, by rw [xY]; linarith,
          by rw [xU]; linarith⟩ tot β0 xU xV (by rw [xX]; exact γX)
        (by rw [xY]; linarith) (by rw [xX, xY]; linarith)
      refine ⟨x, two D (Or.inr mem) X U nXU (by rw [xX]; linarith) (by rw [xU, hβ]; linarith) ?_⟩
      rw [xX, xU, hβ]; linarith
  · -- B2
    rw [not_lt] at B
    have DV : b - a - 2 * ε ≤ 1 - p - mu - mv - 2 * (z V - mv) := by linarith
    have DVz : z X + z Y - p / 2 + ((z U - mu) - (z V - mv)) ≤
        1 - p - mu - mv - 2 * (z V - mv) := by linarith
    by_cases c1 : z Y < 1 - p - mu - mv - 2 * (z V - mv) ∧ z Y + z V < v {δ, Y.1, V.1} - p / 2
    · obtain ⟨c1, c2⟩ := c1
      obtain ⟨γ, γ0, γg, γD, γP⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ g ∧
          z Y + 3 * γ ≤ 1 - p - mu - mv - 2 * (z V - mv) ∧
          z Y + z V + 2 * γ ≤ v {δ, Y.1, V.1} - p / 2 := by
        refine ⟨min g (min ((1 - p - mu - mv - 2 * (z V - mv) - z Y) / 3)
          ((v {δ, Y.1, V.1} - p / 2 - (z Y + z V)) / 2)),
          lt_min g0 (lt_min (by linarith) (by linarith)), min_le_left _ _, ?_, ?_⟩
        · have := (min_le_right g _).trans (min_le_left
            ((1 - p - mu - mv - 2 * (z V - mv) - z Y) / 3)
            ((v {δ, Y.1, V.1} - p / 2 - (z Y + z V)) / 2))
          linarith
        · have := (min_le_right g _).trans (min_le_right
            ((1 - p - mu - mv - 2 * (z V - mv) - z Y) / 3)
            ((v {δ, Y.1, V.1} - p / 2 - (z Y + z V)) / 2))
          linarith
      obtain ⟨β, hβ⟩ : ∃ β, β = z V - mv + γ := ⟨_, rfl⟩
      obtain ⟨Dv, hD⟩ : ∃ r, r = 1 - p - mu - mv - 2 * β := ⟨_, rfl⟩
      have D1 : a + ε ≤ Dv := by rw [hD, hβ]; linarith
      have D2 : z Y + γ ≤ Dv := by rw [hD, hβ]; linarith
      have D3 : Dv - (z Y + γ) ≤ mx := by rw [hD, hβ]; linarith
      have zYm : z Y + γ ≤ my := by linarith
      obtain ⟨x, xX, xV, xY, xU⟩ := vec D (Dv - (z Y + γ)) (mv + β) (z Y + γ) (mu + β)
      have β0 : 0 ≤ β := by rw [hβ]; linarith
      have tot : x X + x V + x Y + x U = 1 - p := by rw [xX, xV, xY, xU, hD]; ring
      have mem := inP D x β ⟨by rw [xX]; linarith, by rw [xV]; linarith, by rw [xY]; linarith,
          by rw [xU]; linarith⟩ tot β0 xU xV (by rw [xX]; exact D3)
        (by rw [xY]; exact zYm) (by rw [xX, xY]; linarith)
      refine ⟨x, two D (Or.inr mem) Y V nVY.symm (by rw [xY]; linarith)
        (by rw [xV, hβ]; linarith) ?_⟩
      rw [xY, xV, hβ]; linarith
    · have key : z X + z U + 3 * g ≤ v {δ, X.1, U.1} - p / 2 ∧
          a + ε + 2 * g ≤ 1 - p - mu - mv - 2 * (z U - mu) ∧
          z X + 3 * g < 1 - p - mu - mv - 2 * (z U - mu) ∧ z X + g ≤ mx := by
        rw [not_and_or, not_lt, not_lt] at c1
        by_cases c2 : v {δ, Y.1, V.1} - p / 2 ≤ z Y + z V
        · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have c3 : 1 - p - mu - mv - 2 * (z V - mv) ≤ z Y := c1.resolve_right c2
          have zXc : z X + ((z U - mu) - (z V - mv)) ≤ p / 2 := by linarith
          have zU' : 2 * z U ≤ 1 - b + 7 * ε := by linarith
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨k1, k2, k3, k4⟩ := key
      obtain ⟨β, hβ⟩ : ∃ β, β = z U - mu + g := ⟨_, rfl⟩
      obtain ⟨Dv, hD⟩ : ∃ r, r = 1 - p - mu - mv - 2 * β := ⟨_, rfl⟩
      have D1 : a + ε ≤ Dv := by rw [hD, hβ]; linarith
      have D2 : z X + g ≤ Dv := by rw [hD, hβ]; linarith
      have D3 : Dv ≤ b + ε := by rw [hD, hβ]; linarith
      obtain ⟨x, xX, xV, xY, xU⟩ := vec D (z X + g) (mv + β) (Dv - (z X + g)) (mu + β)
      have β0 : 0 ≤ β := by rw [hβ]; linarith
      have tot : x X + x V + x Y + x U = 1 - p := by rw [xX, xV, xY, xU, hD]; ring
      have mem := inP D x β ⟨by rw [xX]; linarith, by rw [xV]; linarith, by rw [xY]; linarith,
          by rw [xU]; linarith⟩ tot β0 xU xV (by rw [xX]; exact k4)
        (by rw [xY]; linarith) (by rw [xX, xY]; linarith)
      refine ⟨x, two D (Or.inr mem) X U nXU (by rw [xX]; linarith) (by rw [xU, hβ]; linarith) ?_⟩
      rw [xX, xU, hβ]; linarith

/-- The data of a labelled design. -/
lemma data (N : Num v a b ε) (de : d ≠ e) (δ δ' : Fin 6)
    (dd : ({δ, δ'} : Finset (Fin 6)) = {d, e}) (ne : δ ≠ δ') {x w y u : Fin 6}
    (L : Lab v δ δ' x w y u) (xT : x ∈ Tde d e) (wT : w ∈ Tde d e) (yT : y ∈ Tde d e)
    (uT : u ∈ Tde d e) :
    Data (v := v) d e δ ⟨x, xT⟩ ⟨w, wT⟩ ⟨y, yT⟩ ⟨u, uT⟩ a b ε (v {d, e}) := by
  have S := N.toSetting
  have ε0 := S.ε0
  have b2 := S.b2
  obtain ⟨-, xw, xy, xu, wy, wu, yu⟩ := L.ne
  have four : (Tde d e).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair de]
  have pde := S.pair d e de
  have out : ∀ t : Tde d e, t.1 ≠ d ∧ t.1 ≠ e := fun t => by
    have := (mem_sdiff.1 t.2).2
    simpa [not_or] using this
  have δm : δ = d ∨ δ = e := by
    have : δ ∈ ({d, e} : Finset (Fin 6)) := dd ▸ mem_insert_self _ _
    simpa using this
  have δT : ∀ t : Tde d e, δ ≠ t.1 := fun t c => by
    rcases δm with h | h
    exacts [(out t).1 (c ▸ h), (out t).2 (c ▸ h)]
  have dS : ({δ, δ'} : Finset (Fin 6)) = {d, e} := dd
  have set3 : ∀ t : Fin 6, ({δ, δ', t} : Finset (Fin 6)) = {d, e, t} := fun t => by
    have : ∀ s : Finset (Fin 6), s = {δ, δ'} → insert t s = insert t {d, e} := fun s h => by
      rw [h, dS]
    have e1 : ({δ, δ', t} : Finset (Fin 6)) = insert t {δ, δ'} := by
      ext i; simp only [mem_insert, mem_singleton]; tauto
    have e2 : ({d, e, t} : Finset (Fin 6)) = insert t {d, e} := by
      ext i; simp only [mem_insert, mem_singleton]; tauto
    rw [e1, e2, dS]
  have c3 : ∀ t : Tde d e, ({d, e, t.1} : Finset (Fin 6)).card = 3 := fun t =>
    card3 de (out t).1.symm (out t).2.symm
  have co : ∀ t : Tde d e, v ((Tde d e).erase t.1) = 1 - v {d, e, t.1} := fun t => by
    have c : ({d, e, t.1} : Finset (Fin 6))ᶜ = (Tde d e).erase t.1 := by
      ext i
      simp only [mem_compl, mem_insert, mem_singleton, mem_erase, mem_sdiff, mem_univ,
        true_and, not_or]
      tauto
    have := S.cs {d, e, t.1}
    rw [c, S.one] at this
    linarith
  have qv : q v (Tde d e) (VNM.TheoremU.pay v d e) = 1 - v {d, e} := by
    have payd : VNM.TheoremU.pay v d e d = v {d, e} / 2 := by unfold VNM.TheoremU.pay; rw [if_pos (Or.inl rfl)]
    have paye : VNM.TheoremU.pay v d e e = v {d, e} / 2 := by unfold VNM.TheoremU.pay; rw [if_pos (Or.inr rfl)]
    have c : (Tde d e)ᶜ = {d, e} := by
      rw [compl_eq_univ_sdiff, _root_.sdiff_sdiff_eq_self (subset_univ _)]
    unfold q
    rw [S.one, c, sum_pair de, payd, paye]; ring
  have tot : red v d e univ = 1 - v {d, e} := by
    unfold red VNM.Product.sub; rw [if_pos rfl, qv]
  have subP : ∀ P : Finset (Tde d e), P.card < 4 → red v d e P =
      v (P.map (Function.Embedding.subtype _)) := fun P hP => by
    have nu : P ≠ univ := fun c => by
      rw [c, card_univ, Fintype.card_coe, four] at hP; omega
    unfold red VNM.Product.sub restrict; rw [if_neg nu]
  have pr : ∀ s t : Tde d e, s ≠ t → a - ε ≤ v {s.1, t.1} ∧ v {s.1, t.1} ≤ a + ε := fun s t st =>
    S.pair _ _ fun c => st (Subtype.ext c)
  have strong : ∀ (R : Finset (Fin 6)), R.card = 3 → St v R →
      1 - b - ε ≤ v R ∧ v R ≤ 1 - b + ε := fun R k s => S.strong R k s
  have weak : ∀ (R : Finset (Fin 6)), R.card = 3 → ¬ St v R → b - ε ≤ v R ∧ v R ≤ b + ε :=
    fun R k s => S.weak R k s
  have eX := L.eX
  have eY := L.eY
  have eU := L.eU
  have eV := L.eV
  rw [set3] at eX eY eU eV
  have sX := strong _ (c3 ⟨x, xT⟩) eX
  have sY := strong _ (c3 ⟨y, yT⟩) eY
  have sU := weak _ (c3 ⟨u, uT⟩) eU
  have sV := weak _ (c3 ⟨w, wT⟩) eV
  have cd : ∀ i j : Tde d e, i.1 ≠ j.1 → ({δ, i.1, j.1} : Finset (Fin 6)).card = 3 :=
    fun i j ij => card3 (δT i) (δT j) ij
  have XY := weak _ (cd ⟨x, xT⟩ ⟨y, yT⟩ xy) L.XY
  have XU := strong _ (cd ⟨x, xT⟩ ⟨u, uT⟩ xu) L.XU
  have YV := strong _ (cd ⟨y, yT⟩ ⟨w, wT⟩ wy.symm) L.YV
  have UV := strong _ (cd ⟨u, uT⟩ ⟨w, wT⟩ wu.symm) L.UV
  have ne' : ∀ {i j : Fin 6} (hi : i ∈ Tde d e) (hj : j ∈ Tde d e), i ≠ j →
      (⟨i, hi⟩ : Tde d e) ≠ ⟨j, hj⟩ := fun _ _ h c => h (congrArg Subtype.val c)
  have δ'm : δ' = d ∨ δ' = e := by
    have : δ' ∈ ({d, e} : Finset (Fin 6)) := dd ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa using this
  have δ'T : ∀ t : Tde d e, δ' ≠ t.1 := fun t c => by
    rcases δ'm with h | h
    exacts [(out t).1 (c ▸ h), (out t).2 (c ▸ h)]
  have XVY : 1 - a - ε ≤ v (insert δ ({x, w, y} : Finset (Fin 6))) := by
    have six : ∀ i : Fin 6, i ∈ Tde d e → i = x ∨ i = w ∨ i = y ∨ i = u := by
      have e4 : ({x, w, y, u} : Finset (Fin 6)) = Tde d e := by
        refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
        · simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> assumption
        · rw [four, card_insert_of_notMem (by simp [xw, xy, xu]),
            card_insert_of_notMem (by simp [wy, wu]), card_pair yu]
      intro i hi
      rw [← e4] at hi
      simpa only [mem_insert, mem_singleton] using hi
    have comp : (insert δ ({x, w, y} : Finset (Fin 6)))ᶜ = {δ', u} := by
      have mT : ∀ i, i ∈ Tde d e ↔ i ≠ δ ∧ i ≠ δ' := fun i => by
        rw [mem_sdiff, ← dd, mem_insert, mem_singleton, not_or]
        exact and_iff_right (mem_univ _)
      ext i
      rw [mem_compl, mem_insert, mem_insert, mem_insert, mem_singleton, mem_insert, mem_singleton]
      constructor
      · intro hi
        simp only [not_or] at hi
        by_cases c : i = δ'
        · exact Or.inl c
        rcases six i ((mT i).2 ⟨hi.1, c⟩) with h | h | h | h
        exacts [absurd h hi.2.1, absurd h hi.2.2.1, absurd h hi.2.2.2, Or.inr h]
      · rintro (rfl | rfl) (h | h | h | h)
        · exact ne h.symm
        · exact δ'T ⟨x, xT⟩ h
        · exact δ'T ⟨w, wT⟩ h
        · exact δ'T ⟨y, yT⟩ h
        · exact δT ⟨i, uT⟩ h.symm
        · exact xu h.symm
        · exact wu h.symm
        · exact yu h.symm
    have s := S.cs (insert δ ({x, w, y} : Finset (Fin 6)))
    rw [comp, S.one] at s
    have := (S.pair δ' u (δ'T ⟨u, uT⟩)).2
    linarith
  have XVY0 : v {x, w, y} = 1 - v {d, e, u} := by
    rw [← co ⟨u, uT⟩]
    congr 1
    refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [mem_erase.2 ⟨xu, xT⟩, mem_erase.2 ⟨wu, wT⟩, mem_erase.2 ⟨yu, yT⟩]
    · rw [card_erase_of_mem uT, four, card3 xw xy wy]
  have sum : ∀ f : Tde d e → ℝ, ∑ t, f t =
      f ⟨x, xT⟩ + f ⟨w, wT⟩ + f ⟨y, yT⟩ + f ⟨u, uT⟩ := by
    intro f
    have e' : (univ : Finset (Tde d e)) = {⟨x, xT⟩, ⟨w, wT⟩, ⟨y, yT⟩, ⟨u, uT⟩} := by
      refine (eq_univ_of_card _ ?_).symm
      rw [card_insert_of_notMem (by simp [ne' xT wT xw, ne' xT yT xy, ne' xT uT xu]),
        card_insert_of_notMem (by simp [ne' wT yT wy, ne' wT uT wu]), card_pair (ne' yT uT yu),
        Fintype.card_coe, four]
    rw [e', sum_insert (by simp [ne' xT wT xw, ne' xT yT xy, ne' xT uT xu]),
      sum_insert (by simp [ne' wT yT wy, ne' wT uT wu]), sum_pair (ne' yT uT yu)]
    ring
  have p3 : ∀ R : ℝ, ∀ l h : ℝ, l ≤ R ∧ R ≤ h → l - v {d, e} ≤ R - v {d, e} ∧
      R - v {d, e} ≤ h - v {d, e} := fun R l h k => ⟨by linarith [k.1], by linarith [k.2]⟩
  refine
    { ne := ⟨ne' xT wT xw, ne' xT yT xy, ne' xT uT xu, ne' wT yT wy, ne' wT uT wu,
        ne' yT uT yu⟩
      pdef := rfl
      pl := pde.1
      pu := pde.2
      m := fun t => ?_
      mX := p3 _ _ _ sX
      mY := p3 _ _ _ sY
      mU := p3 _ _ _ sU
      mV := p3 _ _ _ sV
      tot := tot
      w2 := fun s t st => ?_
      pr := pr
      dj := fun t => (S.pair δ t.1 (δT t)).1
      XY := XY
      XU := XU.1
      YV := YV.1
      UV := UV
      XVY := XVY
      XVY0 := XVY0
      sum := sum }
  · unfold VNM.FourD.m
    have c : ((univ : Finset (Tde d e)).erase t).card < 4 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, four]; decide
    rw [tot, subP _ c, VNM.Large.erase_map, co]; ring
  · rw [subP _ (card_le_two.trans_lt (by decide)), map_insert, map_singleton]; rfl

/-- The case of one underpaid outsider `δ`. -/
lemma main (N : Num v a b ε) (de : d ≠ e) (δ δ' : Fin 6)
    (dd : ({δ, δ'} : Finset (Fin 6)) = {d, e}) (ne : δ ≠ δ') {x w y u : Fin 6}
    (L : Lab v δ δ' x w y u) (xT : x ∈ Tde d e) (wT : w ∈ Tde d e) (yT : y ∈ Tde d e)
    (uT : u ∈ Tde d e) (z : Tde d e → ℝ) (z0 : ∀ t, 0 ≤ z t)
    (zs : ∑ t, z t ≤ 1 - v {d, e} / 2) : ∃ r, Beats v d e δ z r := by
  set X : Tde d e := ⟨x, xT⟩ with hX
  set V : Tde d e := ⟨w, wT⟩ with hV
  set Y : Tde d e := ⟨y, yT⟩ with hY
  set U : Tde d e := ⟨u, uT⟩ with hU
  have D : Data (v := v) d e δ X V Y U a b ε (v {d, e}) := data N de δ δ' dd ne L xT wT yT uT
  have S := N.toSetting
  have a0 := N.a0
  have a15 := N.a15
  have ε25 := N.ε25
  have ε0 := S.ε0
  have b1 := N.b1
  have b5 := N.b5
  have pl := D.pl
  have pu := D.pu
  have four : Fintype.card (Tde d e) = 4 := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair de]
  have mbig : ∀ t : Tde d e, b - a - 2 * ε ≤ v {d, e, t.1} - v {d, e} := fun t => by
    rcases cases4 D t with h | h | h | h <;> rw [h]
    · linarith [D.mX.1]
    · linarith [D.mV.1]
    · linarith [D.mY.1]
    · linarith [D.mU.1]
  have zs' := zs
  rw [D.sum] at zs'
  by_cases c1 : ∃ j : Tde d e, z j < v {δ, j.1} - v {d, e} / 2
  · -- step 1
    obtain ⟨j, hj⟩ := c1
    set τ := v {δ, j.1} - v {d, e} / 2 with hτ
    have δj : v {δ, j.1} ≤ a + ε := by
      have : δ ≠ j.1 := fun c => by
        have : δ ∈ ({d, e} : Finset (Fin 6)) := dd ▸ mem_insert_self _ _
        exact (mem_sdiff.1 j.2).2 (c ▸ this)
      exact (S.pair δ j.1 this).2
    have τ0 : 0 ≤ τ := by rw [hτ]; linarith [D.dj j]
    have τa : τ ≤ a + ε := by rw [hτ]; linarith
    have τl : a / 2 - 3 * ε / 2 ≤ τ := by rw [hτ]; linarith [D.dj j]
    obtain ⟨l0, hl⟩ : ∃ l0 : Tde d e → ℝ, ∀ t, l0 t = if t = j then τ else a + ε :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨up, hu⟩ : ∃ up : Tde d e → ℝ,
        ∀ t, up t = if t = j then τ else v {d, e, t.1} - v {d, e} := ⟨_, fun _ => rfl⟩
    have lu : ∀ t ∈ (univ : Finset (Tde d e)), l0 t ≤ up t := fun t _ => by
      rw [hl, hu]
      split_ifs
      exacts [le_rfl, by linarith [mbig t]]
    have ls : ∑ t, l0 t ≤ 1 - v {d, e} := by
      have : ∑ t, l0 t ≤ ∑ _t : Tde d e, (a + ε) := sum_le_sum fun t _ => by
        rw [hl]; split_ifs; exacts [τa, le_rfl]
      rw [sum_const, card_univ, four, nsmul_eq_mul] at this
      push_cast at this
      linarith
    have us : 1 - v {d, e} ≤ ∑ t, up t := by
      obtain ⟨nXV, nXY, nXU, nVY, nVU, nYU⟩ := D.ne
      rw [D.sum, hu, hu, hu, hu]
      rcases cases4 D j with h | h | h | h
      · rw [if_pos h.symm, if_neg (h ▸ nXV.symm), if_neg (h ▸ nXY.symm),
          if_neg (h ▸ nXU.symm)]
        linarith [D.mV.1, D.mY.1, D.mU.1]
      · rw [if_neg (h ▸ nXV), if_pos h.symm, if_neg (h ▸ nVY.symm), if_neg (h ▸ nVU.symm)]
        linarith [D.mX.1, D.mY.1, D.mU.1]
      · rw [if_neg (h ▸ nXY), if_neg (h ▸ nVY), if_pos h.symm, if_neg (h ▸ nYU.symm)]
        linarith [D.mX.1, D.mV.1, D.mU.1]
      · rw [if_neg (h ▸ nXU), if_neg (h ▸ nVU), if_neg (h ▸ nYU), if_pos h.symm]
        linarith [D.mX.1, D.mV.1, D.mY.1]
    obtain ⟨r, rb, rs⟩ := VNM.Large.fill univ l0 up lu _ ls us
    have rj : r j = τ := by
      have h1 := (rb j (mem_univ _)).1
      have h2 := (rb j (mem_univ _)).2
      rw [hl, if_pos rfl] at h1
      rw [hu, if_pos rfl] at h2
      exact le_antisymm h2 h1
    have ro : ∀ t, t ≠ j → a + ε ≤ r t := fun t tj => by
      have := (rb t (mem_univ _)).1
      rwa [hl, if_neg tj] at this
    have r0 : ∀ t, 0 ≤ r t := fun t => by
      by_cases c : t = j
      · rw [c, rj]; exact τ0
      · linarith [ro t c]
    have rm : ∀ t : Tde d e, r t ≤ v {d, e, t.1} - v {d, e} := fun t => by
      have := (rb t (mem_univ _)).2
      rw [hu] at this
      split_ifs at this with c
      · rw [c] at this ⊢
        linarith [mbig j]
      · exact this
    have rp : ∀ s t : Tde d e, s ≠ t → v {s.1, t.1} ≤ r s + r t := fun s t st => by
      have := (D.pr s t st).2
      by_cases c : s = j
      · have := ro t fun h => st (c.trans h.symm)
        linarith [r0 s]
      · linarith [ro s c, r0 t]
    obtain ⟨nXV, nXY, nXU, nVY, nVU, nYU⟩ := D.ne
    have mem := inC D r ⟨r0 _, r0 _, r0 _, r0 _⟩ (by rw [← D.sum, rs])
      ⟨rm _, rm _, rm _, rm _⟩ (rp _ _ nXV) (rp _ _ nXY) (rp _ _ nXU) (rp _ _ nVY) (rp _ _ nVU)
      (rp _ _ nYU)
    refine ⟨r, Or.inl mem, {j}, singleton_nonempty _, fun t ht => ?_, Or.inr ?_⟩
    · rw [mem_singleton.1 ht, rj]; exact hj
    · rw [sum_singleton, map_singleton, rj, hτ]
      show v {d, e} / 2 + (v {δ, j.1} - v {d, e} / 2) ≤ v {δ, j.1}
      linarith
  have z1 : ∀ t : Tde d e, v {δ, t.1} - v {d, e} / 2 ≤ z t := fun t =>
    not_lt.1 fun c => c1 ⟨t, c⟩
  obtain ⟨nXV, nXY, nXU, nVY, nVU, nYU⟩ := D.ne
  by_cases c2 : z X + z Y < v {δ, X.1, Y.1} - v {d, e} / 2
  · -- step 2
    have XY := D.XY
    have pXY := D.pr X Y nXY
    set s := max (v {X.1, Y.1}) ((z X + z Y + (v {δ, X.1, Y.1} - v {d, e} / 2)) / 2) with hs
    have s1 : v {X.1, Y.1} ≤ s := le_max_left _ _
    have s2 : z X + z Y < s :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have s3 : s ≤ v {δ, X.1, Y.1} - v {d, e} / 2 := max_le (by linarith) (by linarith)
    have zX := z0 X
    have zY := z0 Y
    set xX := z X + (s - z X - z Y) / 2 with hxX
    set xY := z Y + (s - z X - z Y) / 2 with hxY
    set β := (1 - v {d, e} - (v {d, e, U.1} - v {d, e}) - (v {d, e, V.1} - v {d, e}) - s) / 2
      with hβ
    obtain ⟨r, rX, rV, rY, rU⟩ := vec D xX (v {d, e, V.1} - v {d, e} + β) xY
      (v {d, e, U.1} - v {d, e} + β)
    have tot : r X + r V + r Y + r U = 1 - v {d, e} := by
      rw [rX, rV, rY, rU, hxX, hxY, hβ]; ring
    have big : a + ε ≤ r U ∧ a + ε ≤ r V := by
      rw [rU, rV, hβ]
      constructor <;> linarith [D.mU.1, D.mU.2, D.mV.1, D.mV.2]
    have r0 : 0 ≤ r X ∧ 0 ≤ r V ∧ 0 ≤ r Y ∧ 0 ≤ r U := by
      refine ⟨by rw [rX]; linarith, by linarith [big.2], by rw [rY]; linarith, by linarith [big.1]⟩
    have lX : r X ≤ v {d, e, X.1} - v {d, e} := by rw [rX]; linarith [D.mX.1]
    have lY : r Y ≤ v {d, e, Y.1} - v {d, e} := by rw [rY]; linarith [D.mY.1]
    have rXY : v {X.1, Y.1} ≤ r X + r Y := by rw [rX, rY]; linarith
    have mem : r ∈ VNM.FourD.Cset (red v d e) ∨ r ∈ VNM.FourD.Pset (red v d e) := by
      by_cases β0 : 0 ≤ β
      · exact Or.inr (inP D r β r0 tot β0 rU rV lX lY rXY)
      · rw [not_le] at β0
        refine Or.inl (inC D r r0 tot ⟨lX, by rw [rV]; linarith, lY, by rw [rU]; linarith⟩
          (by linarith [r0.1, big.2, (D.pr X V nXV).2]) rXY
          (by linarith [r0.1, big.1, (D.pr X U nXU).2])
          (by linarith [r0.2.2.1, big.2, (D.pr V Y nVY).2])
          (by linarith [big.1, r0.2.1, (D.pr V U nVU).2])
          (by linarith [r0.2.2.1, big.1, (D.pr Y U nYU).2]))
    refine ⟨r, two D mem X Y nXY (by rw [rX]; linarith) (by rw [rY]; linarith) ?_⟩
    rw [rX, rY]; linarith
  rw [not_lt] at c2
  by_cases ord : z V - (v {d, e, V.1} - v {d, e}) ≤ z U - (v {d, e, U.1} - v {d, e})
  · exact ordered N D z z1 c2 zs' ord
  · -- swap `u, v` and `X, Y`
    have D' : Data (v := v) d e δ Y U X V a b ε (v {d, e}) :=
      { ne := ⟨nYU, nXY.symm, nVY.symm, nXU.symm, nVU.symm, nXV⟩
        pdef := rfl
        pl := D.pl
        pu := D.pu
        m := D.m
        mX := D.mY
        mY := D.mX
        mU := D.mV
        mV := D.mU
        tot := D.tot
        w2 := D.w2
        pr := D.pr
        dj := D.dj
        XY := by rw [show ({δ, Y.1, X.1} : Finset (Fin 6)) = {δ, X.1, Y.1} by rw [pair_comm]]
                 exact D.XY
        XU := D.YV
        YV := D.XU
        UV := by rw [show ({δ, V.1, U.1} : Finset (Fin 6)) = {δ, U.1, V.1} by rw [pair_comm]]
                 exact D.UV
        XVY := by
          have S' := N.toSetting
          have e1 : ({Y.1, U.1, X.1} : Finset (Fin 6)) = {x, u, y} := by
            ext i; simp only [hX, hY, hU, mem_insert, mem_singleton]; tauto
          rw [e1]
          have L' : Lab v δ δ' x w y u := L
          have δm : δ' = d ∨ δ' = e := by
            have : δ' ∈ ({d, e} : Finset (Fin 6)) := dd ▸ mem_insert_of_mem (mem_singleton_self _)
            simpa using this
          have o := L.out
          obtain ⟨-, xw, xy, xu, wy, wu, yu⟩ := L.ne
          have comp : (insert δ ({x, u, y} : Finset (Fin 6)))ᶜ = {δ', w} := by
            refine (eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm
            · rw [mem_compl]
              simp only [mem_insert, mem_singleton] at hi ⊢
              rcases hi with rfl | rfl
              · simp [ne.symm, o.2.1.symm, o.2.2.2.2.2.1.symm, o.2.2.2.2.2.2.2.symm]
              · simp [o.2.2.1, xw.symm, wu, wy]
            · rw [card_compl, card_insert_of_notMem (by
                simp [o.1.symm, o.2.2.2.2.1.symm, o.2.2.2.2.2.2.1.symm]),
                card3 xu xy yu.symm, card_pair o.2.2.2.1.symm]
              rfl
          have s := S'.cs (insert δ ({x, u, y} : Finset (Fin 6)))
          rw [comp, S'.one] at s
          have := (S'.pair δ' w o.2.2.2.1.symm).2
          linarith
        XVY0 := by
          have S' := N.toSetting
          have o := L.out
          obtain ⟨-, xw, xy, xu, wy, wu, yu⟩ := L.ne
          have e1 : ({Y.1, U.1, X.1} : Finset (Fin 6)) = {x, u, y} := by
            ext i; simp only [hX, hY, hU, mem_insert, mem_singleton]; tauto
          rw [e1]
          have out : ∀ t : Tde d e, t.1 ≠ d ∧ t.1 ≠ e := fun t => by
            have := (mem_sdiff.1 t.2).2
            simpa [not_or] using this
          have comp : ({d, e, w} : Finset (Fin 6))ᶜ = {x, u, y} := by
            refine (eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm
            · rw [mem_compl]
              simp only [mem_insert, mem_singleton] at hi ⊢
              rcases hi with rfl | rfl | rfl
              · exact not_or.2 ⟨(out X).1, not_or.2 ⟨(out X).2, xw⟩⟩
              · exact not_or.2 ⟨(out U).1, not_or.2 ⟨(out U).2, wu.symm⟩⟩
              · exact not_or.2 ⟨(out Y).1, not_or.2 ⟨(out Y).2, wy.symm⟩⟩
            · rw [card_compl, card3 de (out V).1.symm (out V).2.symm, card3 xu xy yu.symm]
              rfl
          have s := S'.cs {d, e, w}
          rw [comp, S'.one] at s
          show v {x, u, y} = 1 - v {d, e, w}
          linarith
        sum := fun f => by rw [D.sum]; ring }
    refine ordered N D' z z1 ?_ (by linarith) (le_of_lt (not_le.1 ord))
    rw [show ({δ, Y.1, X.1} : Finset (Fin 6)) = {δ, X.1, Y.1} by rw [pair_comm]]
    linarith

/-! ### The theorem -/

/-- **Theorem 13′.** -/
theorem theorem13 (N : Num v a b ε) (Ds : Design v) (d e : Fin 6) (de : d ≠ e)
    (σ : Tde d e → Tde d e) (hσ : ∀ k, σ k ≠ k) :
    IsStable v (lifted (Tde d e) (VNM.TheoremU.pay v d e) (VNM.FourD.W (red v d e) σ)) := by
  have S := N.toSetting
  have a0 := N.a0
  have a15 := N.a15
  have ε25 := N.ε25
  have b1 := N.b1
  have b5 := N.b5
  have ε0 := S.ε0
  have pde := S.pair d e de
  have four : (Tde d e).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair de]
  have cardT : Fintype.card (Tde d e) = 4 := by rw [Fintype.card_coe, four]
  have c : (Tde d e)ᶜ = {d, e} := by
    rw [compl_eq_univ_sdiff, _root_.sdiff_sdiff_eq_self (subset_univ _)]
  have payd : VNM.TheoremU.pay v d e d = v {d, e} / 2 := by unfold VNM.TheoremU.pay; rw [if_pos (Or.inl rfl)]
  have paye : VNM.TheoremU.pay v d e e = v {d, e} / 2 := by unfold VNM.TheoremU.pay; rw [if_pos (Or.inr rfl)]
  have qv : q v (Tde d e) (VNM.TheoremU.pay v d e) = 1 - v {d, e} := by
    unfold q
    rw [S.one, c, sum_pair de, payd, paye]; ring
  have vT : v (Tde d e) = 1 - v {d, e} := by
    have s := S.cs (Tde d e)
    rw [c, S.one] at s
    linarith
  have pos : ∀ R : Finset (Fin 6), 0 ≤ v R := by
    intro R
    have v0 : v ∅ = 0 := by
      have k := S.cs ∅
      rw [compl_empty] at k
      linarith
    induction R using Finset.induction with
    | empty => exact v0.ge
    | insert i R hi ih =>
      have := S.sa {i} R (by simpa using hi)
      rw [S.zero, ← insert_eq] at this
      linarith
  have ne : (Tde d e).Nonempty := card_pos.1 (by rw [four]; decide)
  have subU : red v d e univ = 1 - v {d, e} := by
    unfold red VNM.Product.sub; rw [if_pos rfl, qv]
  have subP : ∀ P : Finset (Tde d e), P ≠ univ → red v d e P =
      v (P.map (Function.Embedding.subtype _)) := fun P hP => by
    unfold red VNM.Product.sub restrict; rw [if_neg hP]
  have nu : ∀ P : Finset (Tde d e), P.card < 4 → P ≠ univ := fun P hP k => by
    rw [k, card_univ, cardT] at hP; omega
  have img1 : ∀ i : Tde d e, red v d e {i} = 0 := fun i => by
    rw [subP _ (nu _ (by simp)), map_singleton]
    exact S.zero _
  have img2 : ∀ i j : Tde d e, red v d e {i, j} = v {i.1, j.1} := fun i j => by
    rw [subP _ (nu _ (card_le_two.trans_lt (by decide))), map_insert, map_singleton]
    rfl
  have img3 : ∀ r : Tde d e, red v d e (univ.erase r) = v ((Tde d e).erase r.1) := fun r => by
    rw [subP _ (nu _ (by rw [card_erase_of_mem (mem_univ _), card_univ, cardT]; decide)),
      VNM.Large.erase_map]
  have D : VNM.FourD.Hyp (red v d e) := by
    refine ⟨img1, fun i j _ => ?_, fun i j r ij ri rj => ?_, fun i j ij => ?_⟩
    · rw [img2]; exact pos _
    · rw [img2, img3]
      have s : ({i.1, j.1} : Finset (Fin 6)) ⊆ (Tde d e).erase r.1 := by
        intro t ht
        rcases mem_insert.1 ht with h | ht
        · rw [h]; exact mem_erase.2 ⟨fun k => ri (Subtype.ext k.symm), i.2⟩
        · rw [mem_singleton.1 ht]; exact mem_erase.2 ⟨fun k => rj (Subtype.ext k.symm), j.2⟩
      have := S.sa {i.1, j.1} ((Tde d e).erase r.1 \ {i.1, j.1}) disjoint_sdiff
      rw [union_sdiff_of_subset s] at this
      linarith [pos ((Tde d e).erase r.1 \ {i.1, j.1})]
    · have out : i.1 ≠ d ∧ i.1 ≠ e := by
        have := (mem_sdiff.1 i.2).2
        simpa [not_or] using this
      have k3 : ({d, e, i.1} : Finset (Fin 6)).card = 3 := card3 de out.1.symm out.2.symm
      have co : v ((Tde d e).erase i.1) = 1 - v {d, e, i.1} := by
        have k : ({d, e, i.1} : Finset (Fin 6))ᶜ = (Tde d e).erase i.1 := by
          ext t
          simp only [mem_compl, mem_insert, mem_singleton, mem_erase, mem_sdiff, mem_univ,
            true_and, not_or]
          tauto
        have := S.cs {d, e, i.1}
        rw [k, S.one] at this
        linarith
      have low : b - ε ≤ v {d, e, i.1} := by
        by_cases s : St v {d, e, i.1}
        · have := (S.strong _ k3 s).1
          linarith [S.b2]
        · exact (S.weak _ k3 s).1
      have := (S.pair i.1 j.1 fun k => ij (Subtype.ext k)).2
      unfold VNM.FourD.m
      rw [img2, img3, subU, co]
      linarith
  have hW := VNM.FourD.theoremD cardT D σ hσ
  set W := VNM.FourD.W (red v d e) σ with hWdef
  refine (criterion v (Tde d e) (VNM.TheoremU.pay v d e) S.zero ne (fun i _ => ?_) (by rw [qv]; linarith)
    (by rw [qv, vT]) W hW.1).2 ⟨hW, ?_⟩
  · unfold VNM.TheoremU.pay; split_ifs <;> linarith [pos ({d, e} : Finset (Fin 6))]
  intro R hR sub' _ z z0 lo hi
  rw [qv] at lo hi
  rw [c] at sub'
  by_cases both : d ∈ R ∧ e ∈ R
  · obtain ⟨x, xW⟩ : W.Nonempty := by
      refine Set.nonempty_iff_ne_empty.2 fun k => ?_
      have nt : Nonempty (Tde d e) := ne.to_subtype
      have n4 : (0 : ℝ) < Fintype.card (Tde d e) := by rw [cardT]; norm_num
      have dle : v {d, e} ≤ 1 := by linarith
      have imp : (fun _ : Tde d e => (1 - v {d, e}) / Fintype.card (Tde d e)) ∈
          imputations (red v d e) := by
        refine ⟨?_, fun i => ?_⟩
        · rw [subU, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ n4.ne']
        · rw [img1]
          exact div_nonneg (by linarith) n4.le
      obtain ⟨y, yW, -⟩ := hW.external imp (by rw [k]; exact Set.notMem_empty _)
      rw [k] at yW
      exact yW
    refine ⟨x, xW, {d, e}, fun i hi => ?_, ∅, Or.inl (insert_nonempty _ _), ?_,
      fun i hi => absurd hi (notMem_empty _)⟩
    · rcases mem_insert.1 hi with h | h
      · rw [h]; exact both.1
      · rw [mem_singleton.1 h]; exact both.2
    · rw [sum_pair de, payd, paye, sum_empty, map_empty, union_empty]
      linarith
  obtain ⟨δ, δ', dU, dd, nd, pδ, only⟩ : ∃ δ δ' : Fin 6, δ ∈ R ∧
      ({δ, δ'} : Finset (Fin 6)) = {d, e} ∧ δ ≠ δ' ∧ VNM.TheoremU.pay v d e δ = v {d, e} / 2 ∧
      ∑ i ∈ R, VNM.TheoremU.pay v d e i = v {d, e} / 2 := by
    obtain ⟨i, im⟩ := hR
    have mi : i = d ∨ i = e := by simpa using sub' im
    have single : R = {i} := by
      refine eq_singleton_iff_unique_mem.2 ⟨im, fun j hj => ?_⟩
      have mj : j = d ∨ j = e := by simpa using sub' hj
      rcases mi with h | h <;> rcases mj with h' | h'
      · rw [h, h']
      · exact absurd ⟨h ▸ im, h' ▸ hj⟩ both
      · exact absurd ⟨h' ▸ hj, h ▸ im⟩ both
      · rw [h, h']
    rcases mi with h | h
    · exact ⟨d, e, h ▸ im, rfl, de, payd, by rw [single, sum_singleton, h, payd]⟩
    · exact ⟨e, d, h ▸ im, pair_comm _ _, de.symm, paye, by rw [single, sum_singleton, h, paye]⟩
  obtain ⟨x0, w0, y0, u0, L1, L2⟩ := labelled S Ds d e de
  have inT : ∀ t : Fin 6, t ≠ d → t ≠ e → t ∈ Tde d e := fun t h1 h2 =>
    mem_sdiff.2 ⟨mem_univ _, by simp [h1, h2]⟩
  have o := L1.out
  have xT := inT x0 o.1 o.2.1
  have wT := inT w0 o.2.2.1 o.2.2.2.1
  have yT := inT y0 o.2.2.2.2.1 o.2.2.2.2.2.1
  have uT := inT u0 o.2.2.2.2.2.2.1 o.2.2.2.2.2.2.2
  rw [only] at hi
  obtain ⟨x, mem, P, Pne, zx, le⟩ : ∃ r, Beats v d e δ z r := by
    have : δ ∈ ({d, e} : Finset (Fin 6)) := dd ▸ mem_insert_self _ _
    rcases mem_insert.1 this with h | h
    · have h' : δ' = e := by
        have : e ∈ ({δ, δ'} : Finset (Fin 6)) := dd.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.1 this with k | k
        · exact absurd (k.trans h) de.symm
        · exact (mem_singleton.1 k).symm
      subst h h'
      exact main N de _ _ rfl de L1 xT wT yT uT z z0 (by linarith)
    · have h0 := mem_singleton.1 h
      have h' : δ' = d := by
        have : d ∈ ({δ, δ'} : Finset (Fin 6)) := dd.symm ▸ mem_insert_self _ _
        rcases mem_insert.1 this with k | k
        · exact absurd (k.trans h0) de
        · exact (mem_singleton.1 k).symm
      rw [h0]
      exact main N de e d (pair_comm _ _) de.symm L2 xT uT yT wT z z0 (by linarith)
  have xW : x ∈ W := by
    rcases mem with h | h
    exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h))]
  rcases le with le | le
  · refine ⟨x, xW, ∅, empty_subset _, P, Or.inr Pne, ?_, zx⟩
    rw [sum_empty, zero_add, empty_union]
    exact le
  · refine ⟨x, xW, {δ}, singleton_subset_iff.2 dU, P, Or.inr Pne, ?_, zx⟩
    rw [sum_singleton, pδ, ← insert_eq]
    exact le

theorem solvable (N : Num v a b ε) (Ds : Design v) : Solvable v := by
  have cardT : Fintype.card (Tde 0 1) = 4 := by rw [Fintype.card_coe]; rfl
  have e4 : Fin 4 ≃ Tde 0 1 := (Fintype.equivFinOfCardEq cardT).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : Tde 0 1 → Tde 0 1, ∀ k, σ k ≠ k := by
    refine ⟨fun k => e4 (e4.symm k + 1), fun k hk => ?_⟩
    have h1 : e4.symm k + 1 = e4.symm k := by
      have := congrArg e4.symm hk
      rwa [Equiv.symm_apply_apply] at this
    have : ∀ r : Fin 4, r + 1 ≠ r := by decide
    exact this _ h1
  exact ⟨_, theorem13 N Ds 0 1 (by decide) σ hσ⟩

/-! ## A member -/

/-- The design of `LargeNear.blocks` with `b = 3/20`. -/
def tw (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1
  else if S.card = 3 then (if S ∈ blocks then 17 else 3)
  else if S.card = 4 then 19
  else 20

noncomputable def member : Finset (Fin 6) → ℝ := fun S => (tw S : ℝ) / 20

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw_compl : ∀ S : Finset (Fin 6), tw S + tw Sᶜ = tw univ := by decide

/-- `a = 1/20`, `b = 3/20`. -/
lemma member_num : Num member (1 / 20) (3 / 20) 0 := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), tw S = n → member S = n / 20 :=
    fun S n h => by unfold member; rw [h]
  refine ⟨⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  · rw [val _ 0 (by unfold tw; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U dis) (by norm_num)
  · unfold member
    rw [← add_div]
    congr 1
    exact_mod_cast tw_compl S
  · rw [val univ 20 (by decide)]; norm_num
  · rw [val S 1 (by unfold tw; rw [k]; rfl)]; norm_num
  · by_cases z : S ∈ blocks
    · rw [val S 17 (by unfold tw; rw [k, if_pos z]; rfl)]
      right; norm_num
    · rw [val S 3 (by unfold tw; rw [k, if_neg z]; rfl)]
      left; norm_num

lemma member_design : Design member := by
  intro d e de
  have s : ∀ S : Finset (Fin 6), S.card = 3 → (St member S ↔ S ∈ blocks) := fun S k => by
    have : tw S = if S ∈ blocks then 17 else 3 := by unfold tw; rw [k]; rfl
    unfold St member
    rw [this]
    split_ifs with c
    · exact iff_of_true (Or.inl (by norm_num)) c
    · refine iff_of_false (fun h => ?_) c
      rcases h with h | h
      · norm_num at h
      · norm_num at h
  have count : ∀ d e : Fin 6, d ≠ e →
      (univ.filter fun t => t ≠ d ∧ t ≠ e ∧ ({d, e, t} : Finset (Fin 6)) ∈ blocks).card = 2 := by
    decide
  unfold sdeg
  rw [← count d e de]
  congr 1
  exact filter_congr fun t _ => and_congr_right fun td => and_congr_right fun te =>
    s _ (card3 de (Ne.symm td) (Ne.symm te))

theorem member_solvable : Solvable member := solvable member_num member_design

end VNM.Type13

#print axioms VNM.Type13.theorem13
#print axioms VNM.Type13.solvable
#print axioms VNM.Type13.member_solvable
