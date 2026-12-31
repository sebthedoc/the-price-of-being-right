import TheoremD

/-!
FOURPLAYER-frozen-v4, Theorem G4: condition (a) fails only at ordered pairs `(a, j)`, `j ∈ J`, all with the same
short player `a` (player 1 of the hand proof), under `K_j`. Theorem F4 is the case `|J| = 1`.
The points satisfying every pair are partly handled by Theorem D for the game with the violated pairs
lowered to `m a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.FourG

open VNM.FourD

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (a : N) (J : Finset N)

/-- The hypotheses used. -/
structure Hyp : Prop where
  single : ∀ i, v {i} = 0
  nonneg : ∀ i j, i ≠ j → 0 ≤ v {i, j}
  mono : ∀ i j r, i ≠ j → r ≠ i → r ≠ j → v {i, j} ≤ v (univ.erase r)
  /-- (a) at every ordered pair but `(a, j)`, `j ∈ J` -/
  cond : ∀ i j, i ≠ j → ¬ (i = a ∧ j ∈ J) → v {i, j} ≤ m v i
  self : a ∉ J
  ne : J.Nonempty
  big : ∀ j ∈ J, m v a < v {a, j}
  K : ∀ j ∈ J, ∀ k l, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → v univ ≤ v {a, j} + m v k + m v l
  /-- `m a ≥ 0`; automatic unless all three pairs are violated -/
  ma : (∀ j, j ≠ a → j ∈ J) → 0 ≤ m v a
  /-- `f a < m a` when all three pairs are violated and `f a > 0` -/
  fa : (∀ j, j ≠ a → j ∈ J) → 0 < f v a → f v a < m v a

/-- The face `F_j`. -/
def Fset (j : N) : Set (N → ℝ) :=
  {x | Imp v x ∧ Pairs v x ∧ x a + x j = v {a, j} ∧ 0 ≤ x a - m v a ∧
    ∀ i, i ≠ a → i ≠ j → x i - m v i ≤ x a - m v a}

/-- The set of Theorem G4; `σ` chooses the partners. -/
def W (σ : N → N) : Set (N → ℝ) :=
  Cset v ∪ (Pset v ∩ {x | Pairs v x}) ∪ {x | ∃ j ∈ J, x ∈ Fset v a j} ∪ Sset v σ

/-- The game with the violated pairs lowered to `m a`. -/
noncomputable def low : Finset N → ℝ := fun S => if ∃ j ∈ J, S = {a, j} then m v a else v S

variable {v a J}

/-- A point given by four coordinates. -/
lemma mk4 (h4 : Fintype.card N = 4) {i j k l : N} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (xi xj xk xl : ℝ) (h1 : 0 ≤ xi) (h2 : 0 ≤ xj)
    (h3 : 0 ≤ xk) (h5 : 0 ≤ xl) (sum : xi + xj + xk + xl = v univ) :
    ∃ x : N → ℝ, Imp v x ∧ x i = xi ∧ x j = xj ∧ x k = xk ∧ x l = xl := by
  set x : N → ℝ := fun z => if z = i then xi else if z = j then xj else if z = k then xk else xl
    with hx
  have ei : x i = xi := by simp [hx]
  have ej : x j = xj := by simp [hx, ij.symm]
  have ek : x k = xk := by simp [hx, ik.symm, jk.symm]
  have el : x l = xl := by simp [hx, il.symm, jl.symm, kl.symm]
  refine ⟨x, ⟨fun z => ?_, ?_⟩, ei, ej, ek, el⟩
  · rcases mem4 h4 ij ik il jk jl kl z with e | e | e | e <;> rw [e]
    · rw [ei]; exact h1
    · rw [ej]; exact h2
    · rw [ek]; exact h3
    · rw [el]; exact h5
  · rw [sum4 h4 ij ik il jk jl kl, ei, ej, ek, el, sum]

lemma allPairs (h4 : Fintype.card N = 4) {i j k l : N} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) {x : N → ℝ} (p1 : v {i, j} ≤ x i + x j)
    (p2 : v {i, k} ≤ x i + x k) (p3 : v {i, l} ≤ x i + x l) (p4 : v {j, k} ≤ x j + x k)
    (p5 : v {j, l} ≤ x j + x l) (p6 : v {k, l} ≤ x k + x l) : Pairs v x := by
  intro g g' gg
  rcases mem4 h4 ij ik il jk jl kl g with e | e | e | e <;>
    rcases mem4 h4 ij ik il jk jl kl g' with e' | e' | e' | e' <;> rw [e, e'] at gg ⊢ <;>
    first
      | exact absurd rfl gg
      | assumption
      | (rw [pair_comm, add_comm]; assumption)

/-- Points of `C` and of the pieces satisfy every pair (Fact 4 of Theorem D). -/
lemma pairsCP (h4 : Fintype.card N = 4) (h : VNM.FourD.Hyp v) {x : N → ℝ}
    (hx : x ∈ Cset v ∨ x ∈ Pset v) : Pairs v x := by
  intro g g' gg
  rcases hx with hx | ⟨hi, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, xk, xl, pkl⟩
  · exact hx.2.2 g g' gg
  have big : ∀ z : N, z = i ∨ z = j → ∀ y, z ≠ y → v {z, y} ≤ x z + x y := by
    intro z hz y zy
    have : m v z ≤ x z := by
      rcases hz with e | e <;> rw [e] <;> linarith
    linarith [h.a z y zy, hi.1 y]
  by_cases c1 : g = i ∨ g = j
  · exact big g c1 g' gg
  by_cases c2 : g' = i ∨ g' = j
  · have := big g' c2 g gg.symm
    rw [pair_comm]; linarith
  have mm : ∀ z : N, ¬ (z = i ∨ z = j) → z = k ∨ z = l := fun z hz => by
    rcases mem4 h4 ij ik il jk jl kl z with e | e | e | e
    · exact absurd (Or.inl e) hz
    · exact absurd (Or.inr e) hz
    · exact Or.inl e
    · exact Or.inr e
  rcases mm g c1 with e1 | e1 <;> rcases mm g' c2 with e2 | e2 <;> rw [e1, e2] at gg ⊢
  · exact absurd rfl gg
  · exact pkl
  · rw [pair_comm]; linarith
  · exact absurd rfl gg

/-- Domination goes through a pair or through a triple. -/
lemma asDom (h4 : Fintype.card N = 4) (single : ∀ i, v {i} = 0) {x y : N → ℝ} (hx : Imp v x)
    (hy : Imp v y) (dom : Dominates v x y) :
    (∃ g g', g ≠ g' ∧ x g + x g' ≤ v {g, g'} ∧ y g < x g ∧ y g' < x g') ∨
    (∃ r, m v r ≤ x r ∧ x r < y r ∧ ∀ i, i ≠ r → y i < x i) := by
  obtain ⟨S, ne, le, lt⟩ := dom
  have S4 : S.card ≤ 4 := h4 ▸ card_le_univ S
  have := ne.card_pos
  rcases (show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with e | e | e | e
  · obtain ⟨i, rfl⟩ := card_eq_one.1 e
    rw [sum_singleton, single] at le
    linarith [lt i (mem_singleton_self i), hy.1 i]
  · obtain ⟨g, g', gg, rfl⟩ := card_eq_two.1 e
    rw [sum_pair gg] at le
    exact Or.inl ⟨g, g', gg, le, lt g (by simp), lt g' (by simp)⟩
  · obtain ⟨r, hr⟩ := card_eq_one.1 (show Sᶜ.card = 1 by rw [card_compl]; omega)
    have Sr : S = univ.erase r := by rw [← compl_singleton, ← hr, compl_compl]
    have s1 := sum_erase_add univ x (mem_univ r)
    have s2 := sum_erase_add univ y (mem_univ r)
    rw [← Sr] at s1 s2
    have s3 := sum_lt_sum_of_nonempty ne lt
    rw [hx.2] at s1
    rw [hy.2] at s2
    refine Or.inr ⟨r, ?_, by linarith, fun i ir => lt i (by rw [Sr]; simp [ir])⟩
    unfold m
    rw [← Sr]; linarith
  · have : S = univ := eq_univ_of_card S (by omega)
    have s3 := sum_lt_sum_of_nonempty ne lt
    rw [this, hx.2, hy.2] at s3
    exact absurd s3 (lt_irrefl _)

set_option maxHeartbeats 4000000 in
/-- **Theorem G4**. -/
theorem theoremG4 (h4 : Fintype.card N = 4) (h : Hyp v a J) (σ : N → N) (hσ : ∀ k, σ k ≠ k) :
    IsStable v (W v a J σ) := by
  have aJ : ∀ j ∈ J, a ≠ j := fun j hj e => h.self (e ▸ hj)
  -- a second player outside `J`, when `J` is not everything
  have m0 : ∀ i : N, 0 ≤ m v i := by
    have other : ∀ i : N, i ≠ a → 0 ≤ m v i := fun i ia => by
      obtain ⟨x, ix⟩ : ∃ x, i ≠ x := by
        obtain ⟨b, -, -, hb, -⟩ := three_more h4 i; exact ⟨b, hb⟩
      exact le_trans (h.nonneg i x ix) (h.cond i x ix fun z => ia z.1)
    intro i
    by_cases ia : i = a
    swap
    · exact other i ia
    rw [ia]
    by_cases all : ∀ j, j ≠ a → j ∈ J
    · exact h.ma all
    push Not at all
    obtain ⟨l, la, lJ⟩ := all
    exact le_trans (h.nonneg a l la.symm) (h.cond a l la.symm fun z => lJ z.2)
  have vaj : ∀ j ∈ J, v {a, j} ≤ m v j := fun j hj => by
    rw [pair_comm]; exact h.cond j a (aJ j hj).symm fun z => aJ j hj z.1.symm
  have anb : ∀ i j : N, i ≠ j → i ≠ a → v {i, j} ≤ m v i := fun i j ij ia =>
    h.cond i j ij fun x => ia x.1
  have compl : ∀ i j k l : N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v {i, j} + v {k, l} ≤ v univ := by
    intro i j k l ij ik il jk jl kl
    by_cases e : i = a ∧ j ∈ J
    · have h1 := anb j i ij.symm fun x => ij (e.1.trans x.symm)
      have h2 := h.mono k l j kl jk jl
      rw [pair_comm] at h1
      unfold m at h1; linarith
    · have h1 := h.cond i j ij e
      have h2 := h.mono k l i kl ik il
      unfold m at h1; linarith
  have two_le : ∀ i j k : N, i ≠ j → i ≠ k → j ≠ k → v {i, k} + v {j, k} ≤ v univ := by
    intro i j k ij ik jk
    by_cases e : i = a ∧ k ∈ J
    · have h1 := anb j k jk fun x => ij (e.1.trans x.symm)
      have h2 := h.mono i k j ik ij.symm jk
      unfold m at h1; linarith
    · have h1 := h.cond i k ik e
      have h2 := h.mono j k i jk ij ik
      unfold m at h1; linarith
  have esum : ∀ k x y z : N, k ≠ x → k ≠ y → k ≠ z → x ≠ y → x ≠ z → y ≠ z →
      ∑ j ∈ univ.erase k, v {j, k} = v {x, k} + v {y, k} + v {z, k} := by
    intro k x y z kx ky kz xy xz yz
    have : univ.erase k = {x, y, z} := by
      rw [four h4 kx ky kz xy xz yz, erase_insert (by simp [kx, ky, kz])]
    rw [this, sum_insert (by simp [xy, xz]), sum_pair yz, add_assoc]
  have feq : ∀ k x y z : N, k ≠ x → k ≠ y → k ≠ z → x ≠ y → x ≠ z → y ≠ z →
      2 * f v k = v {x, k} + v {y, k} + v {z, k} - v univ := fun k x y z kx ky kz xy xz yz => by
    unfold f; rw [esum k x y z kx ky kz xy xz yz]; ring
  have f_half : ∀ k j : N, j ≠ k → f v k ≤ v {j, k} / 2 := by
    intro k j jk
    obtain ⟨x, y, kx, ky, jx, jy, xy⟩ := two_more h4 jk.symm
    have h1 := feq k j x y jk.symm kx ky jx jy xy
    have h2 := two_le x y k xy kx.symm ky.symm
    linarith
  have f_two : ∀ g k : N, g ≠ k → f v g + f v k ≤ v {g, k} := by
    intro g k gk
    obtain ⟨x, y, gx, gy, kx, ky, xy⟩ := two_more h4 gk
    have h1 := feq g k x y gk gx gy kx ky xy
    have h2 := feq k g x y gk.symm kx ky gx gy xy
    have h3 := compl x g k y gx.symm kx.symm xy gk gy ky
    have h5 := compl y g k x gy.symm ky.symm xy.symm gk gx kx
    rw [pair_comm k g] at h1
    rw [pair_comm k y] at h3
    rw [pair_comm k x] at h5
    linarith
  -- Fact 4
  have fm : ∀ k : N, 0 < f v k → f v k < m v k := by
    intro k fk
    have via : ∀ l, k ≠ l → ¬ (k = a ∧ l ∈ J) → f v k < m v k := fun l kl nv => by
      have h1 := f_half k l kl.symm
      have h2 := h.cond k l kl nv
      rw [pair_comm] at h2
      linarith
    by_cases ka : k = a
    swap
    · obtain ⟨l, kl, la⟩ : ∃ l, k ≠ l ∧ l ≠ a := by
        obtain ⟨x, y, kx, -, ax, -⟩ := two_more h4 ka
        exact ⟨x, kx, ax.symm⟩
      exact via l kl fun z => ka z.1
    by_cases all : ∀ j, j ≠ a → j ∈ J
    · rw [ka] at fk ⊢; exact h.fa all fk
    push Not at all
    obtain ⟨l, la, lJ⟩ := all
    exact via l (ka ▸ la.symm) fun z => lJ z.2
  have fact1 : ∀ x : N → ℝ, Imp v x → Pairs v x → ∀ k, f v k ≤ x k := by
    intro x hx hp k
    obtain ⟨i, j, l, ki, kj, kl, ij, il, jl⟩ := three_more h4 k
    have h1 := feq k i j l ki kj kl ij il jl
    have h2 := hx.2
    rw [sum4 h4 ki kj kl ij il jl] at h2
    linarith [hp i k ki.symm, hp j k kj.symm, hp l k kl.symm]
  -- the lowered game
  set u := low v a J with hu
  have pairne : ∀ S : Finset N, S.card ≠ 2 → ¬ ∃ j ∈ J, S = {a, j} := by
    rintro S c ⟨j, hj, e⟩
    exact c (by rw [e, card_pair (aJ j hj)])
  have u_other : ∀ S : Finset N, (¬ ∃ j ∈ J, S = {a, j}) → u S = v S := fun S e => by
    rw [hu]; exact if_neg e
  have u_viol : ∀ S : Finset N, (∃ j ∈ J, S = {a, j}) → u S = m v a := fun S e => by
    rw [hu]; exact if_pos e
  have u_univ : u univ = v univ := u_other _ (pairne _ (by rw [card_univ, h4]; omega))
  have u_tri : ∀ r : N, u (univ.erase r) = v (univ.erase r) := fun r =>
    u_other _ (pairne _ (by rw [card_erase_of_mem (mem_univ r), card_univ, h4]; omega))
  have u_single : ∀ i : N, u {i} = v {i} := fun i =>
    u_other _ (pairne _ (by rw [card_singleton]; omega))
  have u_m : FourD.m u = FourD.m v := funext fun i => by
    unfold FourD.m; rw [u_univ, u_tri]
  have u_le : ∀ i j : N, u {i, j} ≤ v {i, j} := fun i j => by
    by_cases e : ∃ l ∈ J, ({i, j} : Finset N) = {a, l}
    · rw [u_viol _ e]
      obtain ⟨l, lJ, e⟩ := e
      rw [e]; exact (h.big l lJ).le
    · rw [u_other _ e]
  have uH : VNM.FourD.Hyp u := by
    refine ⟨fun i => by rw [u_single, h.single], fun i j ij => ?_, fun i j r ij ri rj => ?_,
      fun i j ij => ?_⟩
    · by_cases e : ∃ l ∈ J, ({i, j} : Finset N) = {a, l}
      · rw [u_viol _ e]; exact m0 a
      · rw [u_other _ e]; exact h.nonneg i j ij
    · rw [u_tri]; exact (u_le i j).trans (h.mono i j r ij ri rj)
    · rw [u_m]
      by_cases e : ∃ l ∈ J, ({i, j} : Finset N) = {a, l}
      · rw [u_viol _ e]
        obtain ⟨l, lJ, e⟩ := e
        have : i ∈ ({a, l} : Finset N) := e ▸ mem_insert_self _ _
        rcases mem_insert.1 this with x | x
        · rw [x]
        · rw [mem_singleton.1 x]; exact (h.big l lJ).le.trans (vaj l lJ)
      · rw [u_other _ e]
        refine h.cond i j ij fun x => e ⟨j, x.2, by rw [x.1]⟩
  have uD := theoremD h4 uH σ hσ
  have uImp : ∀ x : N → ℝ, Imp u x ↔ Imp v x := fun x => by unfold Imp; rw [u_univ]
  have uPairs : ∀ x : N → ℝ, Pairs v x → Pairs u x := fun x hx i j ij => (u_le i j).trans (hx i j ij)
  have vPairs : ∀ x : N → ℝ, x ∈ Cset u ∨ x ∈ Pset u → (∀ j ∈ J, v {a, j} ≤ x a + x j) →
      Pairs v x := by
    intro x hx hab i j ij
    by_cases e : ∃ l ∈ J, ({i, j} : Finset N) = {a, l}
    · obtain ⟨l, lJ, e⟩ := e
      have s : ∑ z ∈ ({i, j} : Finset N), x z = ∑ z ∈ ({a, l} : Finset N), x z := by rw [e]
      rw [sum_pair ij, sum_pair (aJ l lJ)] at s
      rw [e, s]; exact hab l lJ
    · rw [← u_other _ e]; exact pairsCP h4 uH hx i j ij
  have toC : ∀ x, x ∈ Cset u → Pairs v x → x ∈ Cset v := fun x hx p =>
    ⟨(uImp x).1 hx.1, u_m ▸ hx.2.1, p⟩
  have toP : ∀ x, x ∈ Pset u → Pairs v x → x ∈ Pset v := by
    rintro x ⟨hi, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, xk, xl, -⟩ p
    rw [u_m] at eq ex xk xl
    exact ⟨(uImp x).1 hi, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, xk, xl, p k l kl⟩
  have fromC : ∀ x, x ∈ Cset v → x ∈ Cset u := fun x hx =>
    ⟨(uImp x).2 hx.1, u_m.symm ▸ hx.2.1, uPairs x hx.2.2⟩
  have fromP : ∀ x, x ∈ Pset v → Pairs v x → x ∈ Pset u := by
    rintro x ⟨hi, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, xk, xl, -⟩ p
    refine ⟨(uImp x).2 hi, i, j, k, l, ij, ik, il, jk, jl, kl, ?_⟩
    rw [u_m]
    exact ⟨eq, ex, xk, xl, uPairs x p k l kl⟩
  have msum : v univ ≤ ∑ i, m v i := by
    obtain ⟨j, hj⟩ := h.ne
    obtain ⟨k, l, ak, al, jk, jl, kl⟩ := two_more h4 (aJ j hj)
    rw [sum4 h4 (aJ j hj) ak al jk jl kl]
    linarith [h.K j hj k l kl ak.symm jk.symm al.symm jl.symm, vaj j hj, m0 a]
  -- the segments
  have segv : ∀ k t : N, k ≠ t → ∀ s : ℝ, seg v k t s k = f v k - s ∧
      seg v k t s t = v {k, t} - f v k + s ∧
      ∀ j, j ≠ k → j ≠ t → seg v k t s j = v {j, k} - f v k := by
    intro k t kt s
    refine ⟨by simp [seg], by simp [seg, kt.symm], fun j jk jt => by simp [seg, jk, jt]⟩
  have segImp : ∀ k, ∀ s : ℝ, 0 < f v k → 0 ≤ s → s ≤ f v k → Imp v (seg v k (σ k) s) := by
    intro k s fp s0 s1
    have tk := hσ k
    obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm s
    obtain ⟨x, y, kx, ky, tx, ty, xy⟩ := two_more h4 tk.symm
    have sx := sj x kx.symm tx.symm
    have sy := sj y ky.symm ty.symm
    have h1 := feq k (σ k) x y tk.symm kx ky tx ty xy
    rw [pair_comm (σ k) k] at h1
    have ht := f_half k (σ k) tk
    rw [pair_comm (σ k) k] at ht
    have hx := f_half k x kx.symm
    have hy := f_half k y ky.symm
    refine ⟨fun i => ?_, ?_⟩
    · rcases mem4 h4 tk.symm kx ky tx ty xy i with e | e | e | e <;> rw [e]
      · rw [sk]; linarith
      · rw [st]; linarith [h.nonneg k (σ k) tk.symm]
      · rw [sx]; linarith [h.nonneg x k kx.symm]
      · rw [sy]; linarith [h.nonneg y k ky.symm]
    · rw [sum4 h4 tk.symm kx ky tx ty xy, sk, st, sx, sy]
      linarith
  -- on a segment only player `a`, for `k ∈ J`, can be above `m`
  have segm : ∀ k, ∀ s : ℝ, 0 < f v k → 0 ≤ s → s ≤ f v k → ∀ r, m v r < seg v k (σ k) s r →
      k ∈ J ∧ r = a := by
    intro k s fp s0 s1 r hr
    have tk := hσ k
    obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm s
    by_cases rk : r = k
    · rw [rk, sk] at hr
      linarith [fm k fp]
    by_cases rt : r = σ k
    · rw [rt, st, pair_comm] at hr
      by_cases e : σ k = a ∧ k ∈ J
      · exact ⟨e.2, rt.trans e.1⟩
      · have := h.cond (σ k) k tk e
        linarith
    rw [sj r rk rt] at hr
    by_cases e : r = a ∧ k ∈ J
    · exact ⟨e.2, e.1⟩
    · have := h.cond r k rk e
      linarith
  have segPairs : ∀ k, ∀ s : ℝ, 0 ≤ s → ∀ g g' : N, g ≠ g' → g ≠ k → g' ≠ k →
      v {g, g'} ≤ seg v k (σ k) s g + seg v k (σ k) s g' := by
    intro k s s0 g g' gg gk g'k
    have tk := hσ k
    obtain ⟨-, st, sj⟩ := segv k (σ k) tk.symm s
    obtain ⟨z, zk, zg, zg'⟩ : ∃ z, z ≠ k ∧ z ≠ g ∧ z ≠ g' := by
      obtain ⟨x, y, gx, gy, g'x, g'y, xy⟩ := two_more h4 gg
      rcases mem4 h4 gg gx gy g'x g'y xy k with e | e | e | e
      · exact absurd e.symm gk
      · exact absurd e.symm g'k
      · exact ⟨y, e ▸ xy.symm, gy.symm, g'y.symm⟩
      · exact ⟨x, e ▸ xy, gx.symm, g'x.symm⟩
    have h1 := feq k g g' z gk.symm g'k.symm zk.symm gg zg.symm zg'.symm
    have h2 := compl g g' z k gg zg.symm gk zg'.symm g'k zk
    have lw : ∀ j, j ≠ k → v {j, k} - f v k ≤ seg v k (σ k) s j := by
      intro j jk
      by_cases e : j = σ k
      · rw [e, st, pair_comm]; linarith
      · rw [sj j jk e]
    linarith [lw g gk, lw g' g'k]
  have seg0 : ∀ k i : N, i ≠ k → seg v k (σ k) 0 i = v {i, k} - f v k := by
    intro k i ik
    obtain ⟨-, st, sj⟩ := segv k (σ k) (hσ k).symm 0
    by_cases e : i = σ k
    · rw [e, st, pair_comm, add_zero]
    · exact sj i ik e
  have segQ : ∀ k, 0 < f v k → seg v k (σ k) 0 ∈ Cset v ∨
      (k ∈ J ∧ seg v k (σ k) 0 ∈ Fset v a k) := by
    intro k fp
    have hi := segImp k 0 fp le_rfl fp.le
    have sk := (segv k (σ k) (hσ k).symm 0).1
    rw [sub_zero] at sk
    have pr : Pairs v (seg v k (σ k) 0) := by
      intro g g' gg
      have withk : ∀ j, j ≠ k → v {k, j} ≤ seg v k (σ k) 0 k + seg v k (σ k) 0 j := by
        intro j jk
        rw [sk, seg0 k j jk, pair_comm]; linarith
      by_cases gk : g = k
      · rw [gk]; exact withk g' fun e => gg (gk.trans e.symm)
      by_cases g'k : g' = k
      · rw [g'k, pair_comm, add_comm]; exact withk g gk
      exact segPairs k 0 le_rfl g g' gg gk g'k
    by_cases big : ∃ r, m v r < seg v k (σ k) 0 r
    · obtain ⟨r, hr⟩ := big
      obtain ⟨kJ, ra⟩ := segm k 0 fp le_rfl fp.le r hr
      have ak := aJ k kJ
      have ea := seg0 k a ak
      rw [ra, ea] at hr
      refine Or.inr ⟨kJ, hi, pr, ?_, ?_, fun i ia ik => ?_⟩
      · rw [ea, sk]; ring
      · rw [ea]; linarith
      · rw [seg0 k i ik, ea]
        have := h.cond i k ik fun z => ia z.1
        linarith
    · push Not at big
      exact Or.inl ⟨hi, big, pr⟩
  -- membership
  have inC : ∀ x ∈ Cset v, x ∈ W v a J σ := fun x hx => Or.inl (Or.inl (Or.inl hx))
  have inP : ∀ x ∈ Pset v, Pairs v x → x ∈ W v a J σ := fun x hx p =>
    Or.inl (Or.inl (Or.inr ⟨hx, p⟩))
  have inF : ∀ j ∈ J, ∀ x ∈ Fset v a j, x ∈ W v a J σ := fun j hj x hx =>
    Or.inl (Or.inr ⟨j, hj, hx⟩)
  have inImp : ∀ x ∈ W v a J σ, Imp v x := by
    rintro x (((hx | hx) | ⟨j, -, hx⟩) | ⟨k, s, fp, s0, s1, rfl⟩)
    · exact hx.1
    · exact hx.1.1
    · exact hx.1
    · exact segImp k s fp s0 s1
  have split : ∀ x ∈ W v a J σ,
      (Pairs v x ∧ (x ∈ Cset v ∨ x ∈ Pset v ∨ ∃ j ∈ J, x ∈ Fset v a j)) ∨
      ∃ k s, 0 < f v k ∧ 0 < s ∧ s ≤ f v k ∧ x = seg v k (σ k) s := by
    rintro x (((hx | hx) | ⟨j, hj, hx⟩) | ⟨k, s, fp, s0, s1, rfl⟩)
    · exact Or.inl ⟨hx.2.2, Or.inl hx⟩
    · exact Or.inl ⟨hx.2, Or.inr (Or.inl hx.1)⟩
    · exact Or.inl ⟨hx.2.1, Or.inr (Or.inr ⟨j, hj, hx⟩)⟩
    rcases s0.eq_or_lt with e | e
    · refine Or.inl ?_
      rw [← e]
      rcases segQ k fp with q | ⟨kJ, q⟩
      · exact ⟨q.2.2, Or.inl q⟩
      · exact ⟨q.2.1, Or.inr (Or.inr ⟨k, kJ, q⟩)⟩
    · exact Or.inr ⟨k, s, fp, e, s1, rfl⟩
  have sub : W v a J σ ⊆ imputations v := fun x hx =>
    ⟨(inImp x hx).2, fun i => by rw [h.single]; exact (inImp x hx).1 i⟩
  apply isStable_of sub
  · -- internal stability
    intro x hx y hy hdom
    have xi := inImp x hx
    have yi := inImp y hy
    have dom := asDom h4 h.single xi yi hdom
    rcases split y hy with ⟨yP, yM⟩ | ⟨k, s, fk, s0, s1, ey⟩
    swap
    · -- `y` on a segment
      have tk := hσ k
      obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm s
      rcases dom with ⟨g, g', gg, aff, lg, lg'⟩ | ⟨r, xr, lr, above⟩
      swap
      · -- a triple: then `k ∈ J`, `r = a`
        have yr : m v r < seg v k (σ k) s r := by rw [← ey]; linarith
        obtain ⟨kJ, ra⟩ := segm k s fk s0.le s1 r yr
        rw [ra] at xr lr above
        have ak := aJ k kJ
        obtain ⟨i, l, ai, al, ki, kl, il⟩ := two_more h4 ak
        have sy := yi.2
        rw [sum4 h4 ak ai al ki kl il] at sy
        have yak : y a + y k ≤ v {a, k} := by
          have yk : y k = f v k - s := by rw [ey]; exact sk
          by_cases e : a = σ k
          · have : y a = v {k, a} - f v k + s := by rw [ey, e]; exact st
            rw [pair_comm] at this; linarith
          · have : y a = v {a, k} - f v k := by rw [ey]; exact sj a ak e
            linarith
        have xiK := above i ai.symm
        have xlK := above l al.symm
        have viaSum : v {a, k} ≤ x a + x k → False := fun hs => by
          have sx := xi.2
          rw [sum4 h4 ak ai al ki kl il] at sx
          linarith
        rcases split x hx with ⟨xP, -⟩ | ⟨g0, t, fg, t0, t1, ex⟩
        · exact viaSum (xP a k ak)
        have tg := hσ g0
        obtain ⟨sk', st', sj'⟩ := segv g0 (σ g0) tg.symm t
        by_cases c1 : g0 = k
        · rw [c1] at ex
          obtain ⟨-, -, sj2⟩ := segv k (σ k) tk.symm t
          by_cases e : σ k = a
          · have : x i = y i := by
              rw [ex, ey, sj i ki.symm (e ▸ ai.symm), sj2 i ki.symm (e ▸ ai.symm)]
            linarith
          · have : x a = y a := by
              rw [ex, ey, sj a ak (Ne.symm e), sj2 a ak (Ne.symm e)]
            linarith
        by_cases c2 : g0 = a
        · have : x a = f v g0 - t := by rw [ex, ← c2]; exact sk'
          rw [c2] at this fg
          linarith [fm a fg]
        refine viaSum ?_
        rw [ex]
        exact segPairs g0 t t0.le a k ak (Ne.symm c2) (Ne.symm c1)
      -- the violated pair contains `k` and not the partner
      obtain ⟨l, lk, lt, affk, gk, gl⟩ : ∃ l, l ≠ k ∧ l ≠ σ k ∧ x k + x l ≤ v {k, l} ∧
          y k < x k ∧ y l < x l := by
        have viol : y g + y g' < v {g, g'} := by linarith
        have hasK : g = k ∨ g' = k := by
          by_contra e
          rw [not_or] at e
          rw [ey] at viol
          exact absurd viol (not_lt.2 (segPairs k s s0.le g g' gg e.1 e.2))
        have partner : ∀ j, j ≠ k → j = σ k → y k + y j = v {k, j} := fun j _ e => by
          rw [ey, e, sk, st]; ring
        rcases hasK with e | e
        · have g'k : g' ≠ k := fun z => gg (e.trans z.symm)
          rw [e] at aff lg viol
          exact ⟨g', g'k, fun z => by linarith [partner g' g'k z], aff, lg, lg'⟩
        · have gk' : g ≠ k := fun z => gg (z.trans e.symm)
          rw [e, pair_comm, add_comm] at aff viol
          rw [e] at lg'
          exact ⟨g, gk', fun z => by linarith [partner g gk' z], aff, lg', lg⟩
      have yl : y l = v {l, k} - f v k := by rw [ey]; exact sj l lk lt
      have xk : x k < f v k := by rw [pair_comm] at affk; linarith
      rcases split x hx with ⟨xP, -⟩ | ⟨g0, t, fg, t0, t1, ex⟩
      · exact absurd (fact1 x xi xP k) (not_le.2 xk)
      by_cases e : g0 = k
      · rw [e] at ex
        have : x l = y l := by
          rw [ex, ey, sj l lk lt]
          exact (segv k (σ k) tk.symm t).2.2 l lk lt
        linarith
      have tg := hσ g0
      obtain ⟨-, st', sj'⟩ := segv g0 (σ g0) tg.symm t
      have h1 := f_two g0 k e
      have : v {g0, k} - f v g0 ≤ x k := by
        rw [ex]
        by_cases e' : k = σ g0
        · rw [e', st']; linarith
        · rw [sj' k (Ne.symm e) e', pair_comm]
      linarith
    · -- `y` satisfies every pair
      rcases dom with ⟨g, g', gg, aff, lg, lg'⟩ | ⟨r, xr, lr, above⟩
      · linarith [yP g g' gg]
      rcases split x hx with ⟨xP, xM⟩ | ⟨k, s, fk, s0, s1, ex⟩
      swap
      · have tk := hσ k
        obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm s
        have xk : x k < f v k := by rw [ex, sk]; linarith
        by_cases rk : r = k
        · rw [rk] at xr
          linarith [fm k fk]
        · linarith [above k (Ne.symm rk), fact1 y yi yP k]
      -- both satisfy every pair
      have yr : m v r < y r := lt_of_le_of_lt xr lr
      have viaD : (x ∈ Cset v ∨ x ∈ Pset v) → y ∈ Pset v → False := by
        intro xCP yPs
        have xu : x ∈ FourD.W u σ := by
          rcases xCP with q | q
          · exact Or.inl (Or.inl (Or.inl (fromC x q)))
          · exact Or.inl (Or.inl (Or.inr (fromP x q xP)))
        have yu : y ∈ FourD.W u σ := Or.inl (Or.inl (Or.inr (fromP y yPs yP)))
        obtain ⟨z, zr⟩ : ∃ z, z ≠ r := by
          obtain ⟨b, -, -, rb, -⟩ := three_more h4 r; exact ⟨b, rb.symm⟩
        refine uD.internal xu yu ⟨univ.erase r, ⟨z, mem_erase.2 ⟨zr, mem_univ _⟩⟩, ?_,
          fun i hi => above i (mem_erase.1 hi).1⟩
        have s1 := sum_erase_add univ x (mem_univ r)
        rw [xi.2] at s1
        rw [u_tri]
        unfold m at xr; linarith
      rcases yM with yC | yPs | ⟨j, jJ, yF⟩
      · linarith [yC.2.1 r]
      · rcases xM with q | q | ⟨j, jJ, xF⟩
        · exact viaD (Or.inl q) yPs
        · exact viaD (Or.inr q) yPs
        -- `x ∈ F_j`, `y` in a piece
        obtain ⟨-, -, xab, xa0, xc0⟩ := xF
        have aj := aJ j jJ
        have raj : r = a ∨ r = j := by
          by_contra e
          rw [not_or] at e
          linarith [above a (Ne.symm e.1), above j (Ne.symm e.2), yP a j aj]
        rcases raj with ra | rj
        swap
        · rw [rj] at xr above
          linarith [above a aj, yi.1 a, vaj j jJ]
        rw [ra] at xr lr above yr
        obtain ⟨-, i, i2, k, l, ii, ik, il, jk, jl, kl, eq, ex, yk, yl, -⟩ := yPs
        obtain ⟨j', aj', ey⟩ : ∃ j', a ≠ j' ∧ y j' - m v j' = y a - m v a := by
          rcases mem4 h4 ii ik il jk jl kl a with e | e | e | e
          · exact ⟨i2, e ▸ ii, by rw [e, eq]⟩
          · exact ⟨i, e ▸ ii.symm, by rw [e, eq]⟩
          · rw [e] at yr; linarith
          · rw [e] at yr; linarith
        have xj' := above j' aj'.symm
        by_cases c : j' = j
        · rw [c] at ey xj'
          linarith [m0 a, vaj j jJ]
        · linarith [xc0 j' aj'.symm c]
      · -- `y ∈ F_j`
        obtain ⟨-, -, yab, ya0, yc0⟩ := yF
        have aj := aJ j jJ
        by_cases ra : r = a
        · rw [ra] at above
          obtain ⟨i, l, ai, al, ji, jl, il⟩ := two_more h4 aj
          have s2 := xi.2
          have s3 := yi.2
          rw [sum4 h4 aj ai al ji jl il] at s2 s3
          linarith [above i ai.symm, above l al.symm, xP a j aj]
        by_cases rj : r = j
        · rw [rj] at yr
          linarith [m0 a, vaj j jJ]
        obtain ⟨o, ao, jo, ro⟩ : ∃ o, a ≠ o ∧ j ≠ o ∧ r ≠ o := by
          obtain ⟨c, d, ac, ad, jc, jd, cd⟩ := two_more h4 aj
          by_cases e : r = c
          · exact ⟨d, ad, jd, e ▸ cd⟩
          · exact ⟨c, ac, jc, e⟩
        have yrr := yc0 r ra rj
        have rab := h.K j jJ r o ro ra rj ao.symm jo.symm
        have xa := above a (Ne.symm ra)
        have xb := above j (Ne.symm rj)
        have xo := above o ro.symm
        have sx := xi.2
        have sy := yi.2
        have ar := Ne.symm ra
        have jr := Ne.symm rj
        rw [sum4 h4 aj ar ao jr jo ro] at sx sy
        have xab : v {a, j} < x a + x j := by linarith
        have xam : m v a < x a := by linarith
        rcases xM with q | q | ⟨i, iJ, xF⟩
        · linarith [q.2.1 a]
        swap
        · obtain ⟨-, -, xai, -, -⟩ := xF
          have ai := aJ i iJ
          by_cases ir : i = r
          · rw [ir] at xai iJ
            linarith [vaj r iJ, yi.1 a]
          have xiy : y i < x i := above i ir
          linarith [yP a i ai]
        obtain ⟨-, i, i2, k, l, ii, ik, il, jk, jl, kl, eq, ex, xk, xl, -⟩ := q
        have aij : a = i ∨ a = i2 := by
          rcases mem4 h4 ii ik il jk jl kl a with w | w | w | w
          · exact Or.inl w
          · exact Or.inr w
          · rw [w] at xam; linarith
          · rw [w] at xam; linarith
        obtain ⟨j', aj', ex'⟩ : ∃ j', a ≠ j' ∧ x j' - m v j' = x a - m v a := by
          rcases aij with z | z
          · exact ⟨i2, z ▸ ii, by rw [z, eq]⟩
          · exact ⟨i, z ▸ ii.symm, by rw [z, eq]⟩
        have αβ : y a - m v a < x a - m v a := by linarith
        have rest : ∀ z, z ≠ a → z ≠ j' → x z ≤ m v z := by
          intro z za zj
          have jij : j' = i ∨ j' = i2 := by
            rcases mem4 h4 ii ik il jk jl kl j' with w | w | w | w
            · exact Or.inl w
            · exact Or.inr w
            · rw [w] at ex'; rw [w] at aj'; linarith
            · rw [w] at ex'; rw [w] at aj'; linarith
          rcases mem4 h4 ii ik il jk jl kl z with w | w | w | w
          · rcases aij with p | p
            · exact absurd (w.trans p.symm) za
            rcases jij with q | q
            · exact absurd (w.trans q.symm) zj
            · exact absurd (p.trans q.symm) aj'
          · rcases aij with p | p
            swap
            · exact absurd (w.trans p.symm) za
            rcases jij with q | q
            swap
            · exact absurd (w.trans q.symm) zj
            · exact absurd (p.trans q.symm) aj'
          · rw [w]; exact xk
          · rw [w]; exact xl
        rcases mem4 h4 aj ar ao jr jo ro j' with w | w | w | w
        · exact aj' w.symm
        · have h1 := rest r ra (w ▸ rj)
          have h2 := rest o ao.symm (w ▸ jo.symm)
          rw [w] at ex'
          linarith [vaj j jJ, m0 a]
        · rw [w] at ex'; linarith
        · have h1 := rest r ra (w ▸ ro)
          have h2 := rest j aj.symm (w ▸ jo)
          rw [w] at ex'
          linarith
  · -- external stability
    intro y hyI hn
    have yi : Imp v y := ⟨fun i => h.single i ▸ hyI.2 i, hyI.1⟩
    have viaPair : ∀ x ∈ W v a J σ, ∀ g g' : N, g ≠ g' → x g + x g' ≤ v {g, g'} →
        y g < x g → y g' < x g' → ∃ x ∈ W v a J σ, Dominates v x y := by
      intro x hx g g' gg aff p q
      refine ⟨x, hx, {g, g'}, insert_nonempty _ _, by rw [sum_pair gg]; exact aff, fun i hi => ?_⟩
      rcases mem_insert.1 hi with e | e
      · rw [e]; exact p
      · rw [mem_singleton.1 e]; exact q
    by_cases viol : ∃ g g' : N, g ≠ g' ∧ y g + y g' < v {g, g'}
    · -- Step 1
      by_cases short : ∃ g, y g < f v g
      · obtain ⟨g, yg⟩ := short
        have fp : 0 < f v g := lt_of_le_of_lt (yi.1 g) yg
        have tg := hσ g
        set t := σ g with ht
        obtain ⟨p, r, gp, gr, tp, tr, pr⟩ := two_more h4 tg.symm
        have h1 := feq g t p r tg.symm gp gr tp tr pr
        have ysum := yi.2
        rw [sum4 h4 tg.symm gp gr tp tr pr] at ysum
        have Q : seg v g t 0 ∈ W v a J σ := by
          rcases segQ g fp with q | ⟨gJ, q⟩
          · exact inC _ q
          · exact inF g gJ _ q
        by_cases neg : ∃ j, j ≠ g ∧ y j < v {j, g} - f v g
        · obtain ⟨j, jg, yj⟩ := neg
          obtain ⟨sk, st, sj⟩ := segv g t tg.symm 0
          have Qj : v {j, g} - f v g = seg v g t 0 j := by
            by_cases e : j = t
            · rw [e, st, pair_comm]; ring
            · rw [sj j jg e]
          refine viaPair _ Q g j jg.symm ?_ (by rw [sk]; linarith) (by rw [← Qj]; exact yj)
          rw [sk, ← Qj, pair_comm g j]; linarith
        push Not at neg
        have et := neg t tg
        have ep := neg p gp.symm
        have er := neg r gr.symm
        set δ := f v g - y g with hδ
        have d0 : 0 < δ := by linarith
        have d1 : δ ≤ f v g := by linarith [yi.1 g]
        have tsum : (y t - (v {t, g} - f v g)) + (y p - (v {p, g} - f v g))
            + (y r - (v {r, g} - f v g)) = δ := by
          rw [hδ]; linarith
        by_cases exact0 : y p - (v {p, g} - f v g) = 0 ∧ y r - (v {r, g} - f v g) = 0
        · refine absurd ?_ hn
          refine Or.inr ⟨g, δ, fp, d0.le, d1, funext fun i => ?_⟩
          obtain ⟨sk, st, sj⟩ := segv g t tg.symm δ
          rw [← ht]
          rcases mem4 h4 tg.symm gp gr tp tr pr i with e | e | e | e <;> rw [e]
          · rw [sk, hδ]; ring
          · rw [st, pair_comm g t]; linarith [exact0.1, exact0.2]
          · rw [sj p gp.symm tp.symm]; linarith [exact0.1]
          · rw [sj r gr.symm tr.symm]; linarith [exact0.2]
        have etd : y t - (v {t, g} - f v g) < δ := by
          rcases not_and_or.1 exact0 with e | e
          · have := lt_of_le_of_ne (show 0 ≤ y p - (v {p, g} - f v g) by linarith) (Ne.symm e)
            linarith
          · have := lt_of_le_of_ne (show 0 ≤ y r - (v {r, g} - f v g) by linarith) (Ne.symm e)
            linarith
        set s := (y t - (v {t, g} - f v g) + δ) / 2 with hs
        have s0 : 0 ≤ s := by rw [hs]; linarith
        have s1 : s ≤ f v g := by rw [hs]; linarith
        obtain ⟨sk, st, -⟩ := segv g t tg.symm s
        have mem : seg v g t s ∈ W v a J σ := Or.inr ⟨g, s, fp, s0, s1, by rw [← ht]⟩
        refine viaPair _ mem g t tg.symm (by rw [sk, st]; linarith) (by rw [sk, hs]; linarith) ?_
        rw [st, pair_comm g t, hs]; linarith
      push Not at short
      -- a pair `{k,l}` with prescribed values: a piece point or a core point
      have gen : ∀ k l : N, k ≠ l → ∀ xk xl : ℝ, v {k, l} ≤ m v k → v {k, l} ≤ m v l →
          xk + xl = v {k, l} → y k < xk → y l < xl →
          (∀ i j, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
            v {i, k} ≤ m v i + max 0 ((v univ - m v i - m v j - v {k, l}) / 2) + xk ∧
            v {i, l} ≤ m v i + max 0 ((v univ - m v i - m v j - v {k, l}) / 2) + xl) →
          ∃ x ∈ W v a J σ, Dominates v x y := by
        intro k l kl xk xl wk wl xkl gk gl cond
        obtain ⟨i, j, ki, kj, li, lj, ij⟩ := two_more h4 kl
        have xk0 : 0 ≤ xk := le_trans (yi.1 k) gk.le
        have xl0 : 0 ≤ xl := le_trans (yi.1 l) gl.le
        have xkm : xk ≤ m v k := by linarith
        have xlm : xl ≤ m v l := by linarith
        have ci := cond i j ij ki.symm li.symm kj.symm lj.symm
        have cj := cond j i ij.symm kj.symm lj.symm ki.symm li.symm
        rw [show v univ - m v j - m v i - v {k, l} = v univ - m v i - m v j - v {k, l} by ring] at cj
        have cij := compl i j k l ij ki.symm li.symm kj.symm lj.symm kl
        have wq : v {k, l} ≤ v univ := by linarith [h.nonneg i j ij]
        by_cases big : v {k, l} ≤ v univ - m v i - m v j
        · set β := (v univ - m v i - m v j - v {k, l}) / 2 with hβ
          have β0 : 0 ≤ β := by rw [hβ]; linarith
          rw [max_eq_right β0] at ci cj
          obtain ⟨x, xI, ei, ej, ek, el⟩ := mk4 (v := v) h4 ij ki.symm li.symm kj.symm lj.symm kl
            (m v i + β) (m v j + β) xk xl (by linarith [m0 i]) (by linarith [m0 j]) xk0 xl0
            (by rw [hβ]; linarith)
          have pr : Pairs v x := by
            refine allPairs h4 ij ki.symm li.symm kj.symm lj.symm kl ?_ ?_ ?_ ?_ ?_ ?_
            · rw [ei, ej, hβ]; linarith
            · rw [ei, ek]; linarith [ci.1]
            · rw [ei, el]; linarith [ci.2]
            · rw [ej, ek]; linarith [cj.1]
            · rw [ej, el]; linarith [cj.2]
            · rw [ek, el, xkl]
          have mem : x ∈ Pset v := ⟨xI, i, j, k, l, ij, ki.symm, li.symm, kj.symm, lj.symm, kl,
            by rw [ei, ej]; ring, by rw [ei]; linarith, by rw [ek]; exact xkm,
            by rw [el]; exact xlm, pr k l kl⟩
          exact viaPair x (inP x mem pr) k l kl (by rw [ek, el, xkl]) (by rw [ek]; exact gk)
            (by rw [el]; exact gl)
        push Not at big
        have neg : (v univ - m v i - m v j - v {k, l}) / 2 ≤ 0 := by linarith
        rw [max_eq_left neg] at ci cj
        set Li := max 0 (max (v {i, k} - xk) (v {i, l} - xl)) with hLi
        set Lj := max 0 (max (v {j, k} - xk) (v {j, l} - xl)) with hLj
        have Lim : Li ≤ m v i := max_le (m0 i) (max_le (by linarith [ci.1]) (by linarith [ci.2]))
        have Ljm : Lj ≤ m v j := max_le (m0 j) (max_le (by linarith [cj.1]) (by linarith [cj.2]))
        have one : ∀ z : N, z ≠ k → z ≠ l →
            v {z, k} - xk ≤ v univ - v {k, l} ∧ v {z, l} - xl ≤ v univ - v {k, l} := by
          intro z zk zl
          have h1 := h.mono z k l zk zl.symm kl.symm
          have h3 := h.mono z l k zl zk.symm kl
          unfold m at wk wl
          constructor <;> linarith
        have LL : Li + Lj ≤ v univ - v {k, l} := by
          have fk : v {i, k} + v {j, k} + v {l, k} - v univ = 2 * f v k :=
            (feq k i j l ki kj kl ij li.symm lj.symm).symm
          have fl : v {i, l} + v {j, l} + v {k, l} - v univ = 2 * f v l :=
            (feq l i j k li lj kl.symm ij ki.symm kj.symm).symm
          rw [pair_comm l k] at fk
          have sk := short k
          have sl := short l
          have c1 := compl i k j l ki.symm ij li.symm kj kl lj.symm
          have c2 := compl i l j k li.symm ij ki.symm lj kl.symm kj.symm
          have oi := one i ki.symm li.symm
          have oj := one j kj.symm lj.symm
          have pick : ∀ z : N, max 0 (max (v {z, k} - xk) (v {z, l} - xl)) = 0 ∨
              max 0 (max (v {z, k} - xk) (v {z, l} - xl)) = v {z, k} - xk ∨
              max 0 (max (v {z, k} - xk) (v {z, l} - xl)) = v {z, l} - xl := by
            intro z
            rcases max_choice (0:ℝ) (max (v {z, k} - xk) (v {z, l} - xl)) with p | p
            · exact Or.inl p
            rcases max_choice (v {z, k} - xk) (v {z, l} - xl) with q | q
            · exact Or.inr (Or.inl (p.trans q))
            · exact Or.inr (Or.inr (p.trans q))
          rcases pick i with p | p | p <;> rcases pick j with q | q | q <;>
            rw [← hLi] at p <;> rw [← hLj] at q <;> rw [p, q] <;>
            linarith [oi.1, oi.2, oj.1, oj.2]
        set xi := max Li (v univ - v {k, l} - m v j) with hxi
        set xj := v univ - v {k, l} - xi with hxj
        have xi1 : Li ≤ xi := le_max_left _ _
        have xim : xi ≤ m v i := max_le Lim (by linarith)
        have xjm : xj ≤ m v j := by
          have : v univ - v {k, l} - m v j ≤ xi := le_max_right _ _
          linarith
        have xj1 : Lj ≤ xj := by
          have : xi ≤ v univ - v {k, l} - Lj := max_le (by linarith) (by linarith)
          linarith
        have Li0 : 0 ≤ Li := le_max_left _ _
        have Lj0 : 0 ≤ Lj := le_max_left _ _
        have Lik : v {i, k} - xk ≤ Li := le_trans (le_max_left _ _) (le_max_right _ _)
        have Lil : v {i, l} - xl ≤ Li := le_trans (le_max_right _ _) (le_max_right _ _)
        have Ljk : v {j, k} - xk ≤ Lj := le_trans (le_max_left _ _) (le_max_right _ _)
        have Ljl : v {j, l} - xl ≤ Lj := le_trans (le_max_right _ _) (le_max_right _ _)
        obtain ⟨x, xI, ei, ej, ek, el⟩ := mk4 (v := v) h4 ij ki.symm li.symm kj.symm lj.symm kl
          xi xj xk xl (le_trans Li0 xi1) (le_trans Lj0 xj1) xk0 xl0 (by rw [hxj]; linarith)
        have mem : x ∈ Cset v := by
          refine ⟨xI, fun z => ?_, ?_⟩
          · rcases mem4 h4 ij ki.symm li.symm kj.symm lj.symm kl z with e | e | e | e <;> rw [e]
            · rw [ei]; exact xim
            · rw [ej]; exact xjm
            · rw [ek]; exact xkm
            · rw [el]; exact xlm
          · refine allPairs h4 ij ki.symm li.symm kj.symm lj.symm kl ?_ ?_ ?_ ?_ ?_ ?_
            · rw [ei, ej, hxj]; linarith
            · rw [ei, ek]; linarith
            · rw [ei, el]; linarith
            · rw [ej, ek]; linarith
            · rw [ej, el]; linarith
            · rw [ek, el]; linarith
        exact viaPair x (inC x mem) k l kl (by rw [ek, el, xkl]) (by rw [ek]; exact gk)
          (by rw [el]; exact gl)
      -- a violated pair `{a, j}`, `j ∈ J`
      have viaJ : ∀ j ∈ J, y a + y j < v {a, j} → ∃ x ∈ W v a J σ, Dominates v x y := by
        intro j jJ yab
        have aj := aJ j jJ
        obtain ⟨c, d, ac, ad, jc, jd, cd⟩ := two_more h4 aj
        have K := h.K j jJ c d cd ac.symm jc.symm ad.symm jd.symm
        set xa := y a + (v {a, j} - y a - y j) / 2 with hxa
        set xb := y j + (v {a, j} - y a - y j) / 2 with hxb
        have ga : y a < xa := by rw [hxa]; linarith
        have gb : y j < xb := by rw [hxb]; linarith
        have xab : xa + xb = v {a, j} := by rw [hxa, hxb]; ring
        have xa0 : 0 ≤ xa := le_trans (yi.1 a) ga.le
        have xb0 : 0 ≤ xb := le_trans (yi.1 j) gb.le
        have xbm : xb ≤ m v j := by linarith [vaj j jJ]
        set Lc := max 0 (max (v {c, a} - xa) (v {c, j} - xb)) with hLc
        set Ld := max 0 (max (v {d, a} - xa) (v {d, j} - xb)) with hLd
        have wca : v {c, a} ≤ m v c := anb c a ac.symm ac.symm
        have wcb : v {c, j} ≤ m v c := anb c j jc.symm ac.symm
        have wda : v {d, a} ≤ m v d := anb d a ad.symm ad.symm
        have wdb : v {d, j} ≤ m v d := anb d j jd.symm ad.symm
        have Lcm : Lc ≤ m v c := max_le (m0 c) (max_le (by linarith) (by linarith))
        have Ldm : Ld ≤ m v d := max_le (m0 d) (max_le (by linarith) (by linarith))
        have cab := compl c d a j cd ac.symm jc.symm ad.symm jd.symm aj
        have LL : Lc + Ld ≤ v univ - v {a, j} := by
          have fa : v {c, a} + v {d, a} + v {j, a} - v univ = 2 * f v a :=
            (feq a c d j ac ad aj cd jc.symm jd.symm).symm
          have fb : v {c, j} + v {d, j} + v {a, j} - v univ = 2 * f v j :=
            (feq j c d a jc jd aj.symm cd ac.symm ad.symm).symm
          rw [pair_comm j a] at fa
          have sa := short a
          have sb := short j
          have c1 := compl c a d j ac.symm cd jc.symm ad aj jd.symm
          have c2 := compl c j d a jc.symm cd ac.symm jd aj.symm ad.symm
          have pick : ∀ z : N, max 0 (max (v {z, a} - xa) (v {z, j} - xb)) = 0 ∨
              max 0 (max (v {z, a} - xa) (v {z, j} - xb)) = v {z, a} - xa ∨
              max 0 (max (v {z, a} - xa) (v {z, j} - xb)) = v {z, j} - xb := by
            intro z
            rcases max_choice (0:ℝ) (max (v {z, a} - xa) (v {z, j} - xb)) with p | p
            · exact Or.inl p
            rcases max_choice (v {z, a} - xa) (v {z, j} - xb) with q | q
            · exact Or.inr (Or.inl (p.trans q))
            · exact Or.inr (Or.inr (p.trans q))
          have ta : v {c, a} - xa ≤ v univ - v {a, j} ∧ v {d, a} - xa ≤ v univ - v {a, j} := by
            have m1 := h.mono c a j ac.symm jc aj.symm
            have m2 := h.mono d a j ad.symm jd aj.symm
            have mj : v univ - v (univ.erase j) = m v j := rfl
            have := vaj j jJ
            constructor <;> linarith
          have tb : v {c, j} - xb ≤ v univ - v {a, j} ∧ v {d, j} - xb ≤ v univ - v {a, j} := by
            have k1 := two_le a c j ac aj jc.symm
            have k2 := two_le a d j ad aj jd.symm
            constructor <;> linarith
          rcases pick c with p | p | p <;> rcases pick d with q | q | q <;>
            rw [← hLc] at p <;> rw [← hLd] at q <;> rw [p, q] <;>
            linarith [ta.1, ta.2, tb.1, tb.2, h.nonneg c d cd]
        set xc := max Lc (v univ - v {a, j} - m v d) with hxc
        set xd := v univ - v {a, j} - xc with hxd
        have xc1 : Lc ≤ xc := le_max_left _ _
        have xcm : xc ≤ m v c := max_le Lcm (by linarith)
        have xdm : xd ≤ m v d := by
          have : v univ - v {a, j} - m v d ≤ xc := le_max_right _ _
          linarith
        have xd1 : Ld ≤ xd := by
          have : xc ≤ v univ - v {a, j} - Ld := max_le (by linarith) (by linarith)
          linarith
        have Lc0 : 0 ≤ Lc := le_max_left _ _
        have Ld0 : 0 ≤ Ld := le_max_left _ _
        have Lca : v {c, a} - xa ≤ Lc := le_trans (le_max_left _ _) (le_max_right _ _)
        have Lcb : v {c, j} - xb ≤ Lc := le_trans (le_max_right _ _) (le_max_right _ _)
        have Lda : v {d, a} - xa ≤ Ld := le_trans (le_max_left _ _) (le_max_right _ _)
        have Ldb : v {d, j} - xb ≤ Ld := le_trans (le_max_right _ _) (le_max_right _ _)
        obtain ⟨x, xI, ea, eb, ec, ed⟩ := mk4 (v := v) h4 aj ac ad jc jd cd xa xb xc xd xa0 xb0
          (le_trans Lc0 xc1) (le_trans Ld0 xd1) (by rw [hxd]; linarith)
        have pr : Pairs v x := by
          refine allPairs h4 aj ac ad jc jd cd ?_ ?_ ?_ ?_ ?_ ?_
          · rw [ea, eb, xab]
          · rw [ea, ec, pair_comm]; linarith
          · rw [ea, ed, pair_comm]; linarith
          · rw [eb, ec, pair_comm]; linarith
          · rw [eb, ed, pair_comm]; linarith
          · rw [ec, ed, hxd]; linarith
        have mem : x ∈ W v a J σ := by
          by_cases e : m v a ≤ xa
          · refine inF j jJ x ⟨xI, pr, by rw [ea, eb, xab], by rw [ea]; linarith,
              fun i ia ij => ?_⟩
            rcases mem4 h4 aj ac ad jc jd cd i with g | g | g | g
            · exact absurd g ia
            · exact absurd g ij
            · rw [g, ec, ea]; linarith
            · rw [g, ed, ea]; linarith
          · refine inC x ⟨xI, fun z => ?_, pr⟩
            rcases mem4 h4 aj ac ad jc jd cd z with g | g | g | g <;> rw [g]
            · rw [ea]; linarith
            · rw [eb]; exact xbm
            · rw [ec]; exact xcm
            · rw [ed]; exact xdm
        exact viaPair x mem a j aj (by rw [ea, eb, xab]) (by rw [ea]; exact ga)
          (by rw [eb]; exact gb)
      by_cases someJ : ∃ j ∈ J, y a + y j < v {a, j}
      · obtain ⟨j, jJ, lt⟩ := someJ
        exact viaJ j jJ lt
      push Not at someJ
      obtain ⟨g, g', gg, lt⟩ := viol
      -- a violated pair `{a, l}` with `l ∉ J`
      have withA : ∀ l : N, a ≠ l → y a + y l < v {a, l} →
          ∃ x ∈ W v a J σ, Dominates v x y := by
        intro l al lt
        have lJ : l ∉ J := fun c => absurd (someJ l c) (not_le.2 lt)
        have wa : v {a, l} ≤ m v a := h.cond a l al fun z => lJ z.2
        have wl : v {a, l} ≤ m v l := by
          rw [pair_comm]; exact anb l a al.symm al.symm
        refine gen a l al (y a + (v {a, l} - y a - y l) / 2) (y l + (v {a, l} - y a - y l) / 2)
          wa wl (by ring) (by linarith) (by linarith) fun i j _ ia il _ _ => ?_
        have p := anb i a ia ia
        have q := anb i l il ia
        have := le_max_left (0:ℝ) ((v univ - m v i - m v j - v {a, l}) / 2)
        constructor <;> linarith [yi.1 a, yi.1 l]
      -- a violated pair not containing `a`
      have noA : ∀ k l : N, k ≠ l → a ≠ k → a ≠ l → y k + y l < v {k, l} →
          ∃ x ∈ W v a J σ, Dominates v x y := by
        intro k l kl ak al lt
        obtain ⟨c, ac, kc, lc⟩ : ∃ c, a ≠ c ∧ k ≠ c ∧ l ≠ c := by
          obtain ⟨p, q, kp, kq, lp, lq, pq⟩ := two_more h4 kl
          by_cases e : a = p
          · exact ⟨q, e ▸ pq, kq, lq⟩
          · exact ⟨p, e, kp, lp⟩
        have wk : v {k, l} ≤ m v k := anb k l kl ak.symm
        have wl : v {k, l} ≤ m v l := by rw [pair_comm]; exact anb l k kl.symm al.symm
        set α := (v univ - m v a - m v c - v {k, l}) / 2 with hα
        set hh := max 0 (max α ((v {a, k} - m v a + (v {a, l} - m v a) - v {k, l}) / 2)) with hhd
        have h0 : 0 ≤ hh := le_max_left _ _
        have hα' : α ≤ hh := le_trans (le_max_left _ _) (le_max_right _ _)
        have h3 : (v {a, k} - m v a + (v {a, l} - m v a) - v {k, l}) / 2 ≤ hh :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        -- the face `F_k`
        have face : ∀ k l : N, k ≠ l → a ≠ k → a ≠ l → k ≠ c → l ≠ c → v {k, l} ≤ m v k →
            v {k, l} ≤ m v l → y k + y l < v {k, l} → (v univ - m v a - m v c - v {k, l}) / 2 ≤ hh →
            (v {a, k} - m v a + (v {a, l} - m v a) - v {k, l}) / 2 ≤ hh →
            y k < v {a, k} - m v a - hh → ∃ x ∈ W v a J σ, Dominates v x y := by
          intro k l kl ak al kc lc wk wl lt hα' h3 yk
          have kJ : k ∈ J := by
            by_contra c'
            have := h.cond a k ak fun z => c' z.2
            linarith [yi.1 k]
          set μ := min (v {a, k} - m v a - hh) (v {k, l} - y l) with hμ
          have yμ : y k < μ := lt_min yk (by linarith)
          set z := (y k + μ) / 2 with hz
          have zk : y k < z := by rw [hz]; linarith
          have zμ : z < μ := by rw [hz]; linarith
          have z1 : z < v {a, k} - m v a - hh := lt_of_lt_of_le zμ (min_le_left _ _)
          have z2 : z < v {k, l} - y l := lt_of_lt_of_le zμ (min_le_right _ _)
          have z0 : 0 ≤ z := le_trans (yi.1 k) zk.le
          have k1 := two_le a l k al ak kl.symm
          rw [pair_comm l k] at k1
          have fb := feq k a l c ak.symm kl kc al ac lc
          rw [pair_comm l k, pair_comm c k] at fb
          have sk := short k
          have cac := compl a c k l ac ak al kc.symm lc.symm kl
          have clc := compl l c a k lc al.symm kl.symm ac.symm kc.symm ak
          have xa0 : m v a + hh ≤ v {a, k} - z := by linarith
          have xl0 : 0 ≤ v {k, l} - z := by linarith [yi.1 l]
          have xc0 : 0 ≤ v univ - v {a, k} - (v {k, l} - z) := by linarith
          obtain ⟨x, xI, ea, ek, el, ec⟩ := mk4 (v := v) h4 ak al ac kl kc lc
            (v {a, k} - z) z (v {k, l} - z) (v univ - v {a, k} - (v {k, l} - z))
            (by linarith [m0 a]) z0 xl0 xc0 (by ring)
          have pr : Pairs v x := by
            have wkc : v {k, c} ≤ x k + x c := by rw [ek, ec]; linarith
            have wal : v {a, l} ≤ x a + x l := by rw [ea, el]; linarith
            refine allPairs h4 ak al ac kl kc lc ?_ wal ?_ ?_ wkc ?_
            · rw [ea, ek]; linarith
            · rw [ea, ec]; linarith
            · rw [ek, el]; linarith
            · rw [el, ec]; linarith
          have mem : x ∈ Fset v a k := by
            refine ⟨xI, pr, by rw [ea, ek]; ring, by rw [ea]; linarith, fun i ia ik => ?_⟩
            rcases mem4 h4 ak al ac kl kc lc i with g | g | g | g
            · exact absurd g ia
            · exact absurd g ik
            · rw [g, el, ea]; linarith
            · rw [g, ec, ea]; linarith
          exact viaPair x (inF k kJ x mem) k l kl (by rw [ek, el]; linarith) (by rw [ek]; exact zk)
            (by rw [el]; linarith)
        by_cases c1 : y k < v {a, k} - m v a - hh
        · exact face k l kl ak al kc lc wk wl lt hα' h3 c1
        by_cases c2 : y l < v {a, l} - m v a - hh
        · have e1 : v {l, k} = v {k, l} := by rw [pair_comm]
          exact face l k kl.symm al ak lc kc (e1 ▸ wl) (e1 ▸ wk) (by rw [e1]; linarith)
            (by rw [e1]; exact hα') (by rw [e1]; linarith) c2
        push Not at c1 c2
        have hmax : hh = max 0 α := by
          refine le_antisymm ?_ (max_le h0 hα')
          rcases max_choice (0:ℝ) (max α ((v {a, k} - m v a + (v {a, l} - m v a) - v {k, l}) / 2))
            with p | p
          · rw [hhd, p]; exact le_max_left _ _
          rcases max_choice α ((v {a, k} - m v a + (v {a, l} - m v a) - v {k, l}) / 2) with q | q
          · rw [hhd, p, q]; exact le_max_right _ _
          · have : hh = (v {a, k} - m v a + (v {a, l} - m v a) - v {k, l}) / 2 := by
              rw [hhd, p, q]
            linarith
        set xk := y k + (v {k, l} - y k - y l) / 2 with hxk
        set xl := y l + (v {k, l} - y k - y l) / 2 with hxl
        have gk : y k < xk := by rw [hxk]; linarith
        have gl : y l < xl := by rw [hxl]; linarith
        refine gen k l kl xk xl wk wl (by rw [hxk, hxl]; ring) gk gl
          fun i j ij ik il jk jl => ?_
        have third : ∀ p q : N, p ≠ q → p ≠ k → p ≠ l → q ≠ k → q ≠ l → p ≠ a → q = a := by
          intro p q pq pk pl qk ql pa
          rcases mem4 h4 ak al ac kl kc lc p with g | g | g | g
          · exact absurd g pa
          · exact absurd g pk
          · exact absurd g pl
          rcases mem4 h4 ak al ac kl kc lc q with g' | g' | g' | g'
          · exact g'
          · exact absurd g' qk
          · exact absurd g' ql
          · exact absurd (g.trans g'.symm) pq
        have mx : 0 ≤ max 0 ((v univ - m v i - m v j - v {k, l}) / 2) := le_max_left _ _
        by_cases ia : i = a
        swap
        · have p := anb i k ik ia
          have q := anb i l il ia
          constructor <;> linarith [yi.1 k, yi.1 l]
        have jc : j = c := by
          rcases mem4 h4 ak al ac kl kc lc j with g | g | g | g
          · exact absurd (ia.trans g.symm) ij
          · exact absurd g jk
          · exact absurd g jl
          · exact g
        rw [ia, jc, ← hα, ← hmax]
        constructor <;> linarith
      by_cases ga : g = a
      · rw [ga] at lt gg
        exact withA g' gg lt
      by_cases g'a : g' = a
      · rw [g'a, pair_comm, add_comm] at lt
        exact withA g (g'a ▸ gg.symm) lt
      exact noA g g' gg (Ne.symm ga) (Ne.symm g'a) lt
    -- Step 2: `y` satisfies every pair
    have yP : Pairs v y := fun g g' gg => not_lt.1 fun e => viol ⟨g, g', gg, e⟩
    by_cases nonpos : ∀ i, y i ≤ m v i
    · exact absurd (inC y ⟨yi, nonpos, yP⟩) hn
    by_cases big : ∀ j ∈ J, v {a, j} - m v a ≤ y j
    · -- use Theorem D for the lowered game
      have yuI : y ∈ imputations u :=
        ⟨by rw [u_univ]; exact yi.2, fun i => by rw [u_single, h.single]; exact yi.1 i⟩
      have yuP : Pairs u y := uPairs y yP
      have fle : ∀ k, FourD.f u k ≤ f v k := fun k => by
        unfold FourD.f
        rw [u_univ]
        have := sum_le_sum fun j (_ : j ∈ univ.erase k) => u_le j k
        linarith
      have fy : ∀ k, FourD.f u k ≤ y k := by
        intro k
        obtain ⟨i, j, l, ki, kj, kl, ij, il, jl⟩ := three_more h4 k
        have sm : ∑ j ∈ univ.erase k, u {j, k} = u {i, k} + u {j, k} + u {l, k} := by
          have : univ.erase k = {i, j, l} := by
            rw [four h4 ki kj kl ij il jl, erase_insert (by simp [ki, kj, kl])]
          rw [this, sum_insert (by simp [ij, il]), sum_pair jl, add_assoc]
        have h2 := yi.2
        rw [sum4 h4 ki kj kl ij il jl] at h2
        unfold FourD.f
        rw [sm, u_univ]
        linarith [yuP i k ki.symm, yuP j k kj.symm, yuP l k kl.symm]
      have toBu : ∀ x, x ∈ Bset u → Pairs v x → x ∈ Cset v := by
        rintro x ⟨hi, hm, -⟩ p
        rw [u_m] at hm
        have hi' := (uImp x).1 hi
        have le : ∑ i, x i ≤ ∑ i, m v i := by rw [hi'.2]; exact msum
        have each := (sum_eq_sum_iff_of_le fun i _ => hm i).1
          (le_antisymm (sum_le_sum fun i _ => hm i) le)
        exact ⟨hi', fun i => (each i (mem_univ i)).ge, p⟩
      have yout : y ∉ FourD.W u σ := by
        rintro (((q | q) | q) | ⟨k, s, fk, s0, s1, e⟩)
        · exact hn (inC y (toC y q yP))
        · exact hn (inP y (toP y q yP) yP)
        · exact hn (inC y (toBu y q yP))
        rcases s0.eq_or_lt with z | z
        · have : y ∈ Cset u := by
            have D0 := e
            rw [← z] at D0
            have sImp : Imp u y := (uImp y).2 yi
            have tk := hσ k
            have sk : y k = FourD.f u k := by rw [D0]; simp [seg]
            have st : y (σ k) = u {k, σ k} - FourD.f u k := by rw [D0]; simp [seg, tk]
            have sj : ∀ j, j ≠ k → j ≠ σ k → y j = u {j, k} - FourD.f u k := fun j jk jt => by
              rw [D0]; simp [seg, jk, jt]
            refine ⟨sImp, fun j => ?_, yuP⟩
            rw [u_m]
            have um : ∀ i l : N, i ≠ l → u {i, l} ≤ m v i := fun i l il => u_m ▸ uH.a i l il
            have fk0 := fk.le
            by_cases jk : j = k
            · rw [jk, sk]
              have h3 := fle k
              linarith [fm k (lt_of_lt_of_le fk h3)]
            by_cases jt : j = σ k
            · rw [jt, st, pair_comm]
              linarith [um (σ k) k tk]
            · rw [sj j jk jt]
              linarith [um j k jk]
          exact hn (inC y (toC y this yP))
        · have mk : y k = FourD.f u k - s := by rw [e]; simp [seg]
          linarith [fy k]
      obtain ⟨x, xW, hdom⟩ := uD.external yuI yout
      have xi : Imp v x := by
        have := uD.1 xW
        exact ⟨fun i => by rw [← h.single i, ← u_single i]; exact this.2 i,
          this.1.trans u_univ⟩
      rcases asDom (v := u) h4 (fun i => by rw [u_single, h.single]) ((uImp x).2 xi)
          ((uImp y).2 yi) hdom with ⟨g, g', gg, aff, lg, lg'⟩ | ⟨r, xr, lr, above⟩
      · linarith [yuP g g' gg]
      rw [u_m] at xr
      have xab : ∀ j ∈ J, v {a, j} ≤ x a + x j := by
        intro j jJ
        have aj := aJ j jJ
        have bj := big j jJ
        by_cases ra : r = a
        · rw [ra] at xr above
          linarith [above j aj.symm]
        by_cases rj : r = j
        · rw [rj] at xr above
          linarith [above a aj, yi.1 a, vaj j jJ]
        linarith [above a (Ne.symm ra), above j (Ne.symm rj), yP a j aj]
      have finish : x ∈ W v a J σ → ∃ x ∈ W v a J σ, Dominates v x y := by
        intro xv
        obtain ⟨z, zr⟩ : ∃ z, z ≠ r := by
          obtain ⟨b, -, -, rb, -⟩ := three_more h4 r; exact ⟨b, rb.symm⟩
        refine ⟨x, xv, univ.erase r, ⟨z, mem_erase.2 ⟨zr, mem_univ _⟩⟩, ?_,
          fun i hi => above i (mem_erase.1 hi).1⟩
        have s1 := sum_erase_add univ x (mem_univ r)
        rw [xi.2] at s1
        unfold m at xr; linarith
      rcases xW with ((q | q) | q) | ⟨k, s, fk, s0, s1, e⟩
      · exact finish (inC x (toC x q (vPairs x (Or.inl q) xab)))
      · have p := vPairs x (Or.inr q) xab
        exact finish (inP x (toP x q p) p)
      · obtain ⟨qi, qm, -⟩ := q
        rw [u_m] at qm
        have le : ∑ i, x i ≤ ∑ i, m v i := by rw [xi.2]; exact msum
        have each := (sum_eq_sum_iff_of_le fun i _ => qm i).1
          (le_antisymm (sum_le_sum fun i _ => qm i) le)
        have xC : x ∈ Cset u := by
          refine ⟨(uImp x).2 xi, fun i => by rw [u_m]; exact (each i (mem_univ i)).ge,
            fun i j ij => ?_⟩
          have um : u {i, j} ≤ m v i := u_m ▸ uH.a i j ij
          rw [← each i (mem_univ i)]
          linarith [xi.1 j]
        exact finish (inC x (toC x xC (vPairs x (Or.inl xC) xab)))
      · exfalso
        have mk : x k = FourD.f u k - s := by rw [e]; simp [seg]
        by_cases rk : r = k
        · rw [rk] at xr
          have h3 := fle k
          linarith [fm k (lt_of_lt_of_le fk h3)]
        · linarith [above k (Ne.symm rk), fy k]
    · -- some `y j < δ j`: take the largest shortfall
      push Not at big
      obtain ⟨j0, j0J, j0y⟩ := big
      obtain ⟨j, jJ, jmax⟩ := exists_max_image J (fun j => v {a, j} - m v a - y j) h.ne
      have aj := aJ j jJ
      set γ := v {a, j} - m v a - y j with hγ
      have γ0 : 0 < γ := by
        have := jmax j0 j0J
        linarith
      have short' : ∀ i ∈ J, v {a, i} - m v a - y i ≤ γ := fun i iJ => jmax i iJ
      obtain ⟨k, l, ak, al, jk, jl, kl⟩ := two_more h4 aj
      have sy := yi.2
      rw [sum4 h4 aj ak al jk jl kl] at sy
      set β := y a - m v a with hβ
      have γβ : γ ≤ β := by
        have := yP a j aj
        linarith
      have β0 : 0 < β := by linarith
      have yjm : y j < m v j := by linarith [m0 a, vaj j jJ]
      have viaTriple : ∀ x ∈ W v a J σ, ∀ r : N, m v r ≤ x r → (∀ i, i ≠ r → y i < x i) →
          ∃ x ∈ W v a J σ, Dominates v x y := by
        intro x hx r xr lt
        have c3 : (univ.erase r).card = 3 := by rw [card_erase_of_mem (mem_univ r), card_univ, h4]
        refine ⟨x, hx, univ.erase r, card_pos.1 (by omega), ?_, fun i hi => lt i (mem_erase.1 hi).1⟩
        have s1 := sum_erase_add univ x (mem_univ r)
        rw [(inImp x hx).2] at s1
        unfold m at xr; linarith
      have fill : ∀ l1 l2 h1 h2 R : ℝ, l1 < h1 → l2 < h2 → l1 + l2 < R → R ≤ h1 + h2 →
          ∃ z1 z2 : ℝ, l1 < z1 ∧ z1 ≤ h1 ∧ l2 < z2 ∧ z2 ≤ h2 ∧ z1 + z2 = R := by
        intro l1 l2 h1 h2 R a1 a2 low hi
        have den : 0 < h1 + h2 - l1 - l2 := by linarith
        set t := (R - l1 - l2) / (h1 + h2 - l1 - l2) with ht
        have t0 : 0 < t := div_pos (by linarith) den
        have t1 : t ≤ 1 := (div_le_one den).2 (by linarith)
        have td : t * (h1 + h2 - l1 - l2) = R - l1 - l2 := div_mul_cancel₀ _ den.ne'
        refine ⟨l1 + t * (h1 - l1), l2 + t * (h2 - l2), ?_, ?_, ?_, ?_, ?_⟩
        · have := mul_pos t0 (sub_pos.2 a1); linarith
        · have := mul_le_of_le_one_left (sub_pos.2 a1).le t1; linarith
        · have := mul_pos t0 (sub_pos.2 a2); linarith
        · have := mul_le_of_le_one_left (sub_pos.2 a2).le t1; linarith
        · linear_combination td
      have names : ∀ e e' : N, (e = k ∧ e' = l ∨ e = l ∧ e' = k) → a ≠ e ∧ a ≠ e' ∧ j ≠ e ∧
          j ≠ e' ∧ e ≠ e' ∧ v univ ≤ v {a, j} + m v e + m v e' ∧
          y a + y j + y e + y e' = v univ := by
        rintro e e' (⟨p, q⟩ | ⟨p, q⟩) <;> rw [p, q]
        · exact ⟨ak, al, jk, jl, kl, h.K j jJ k l kl ak.symm jk.symm al.symm jl.symm, sy⟩
        · exact ⟨al, ak, jl, jk, kl.symm,
            h.K j jJ l k kl.symm al.symm jl.symm ak.symm jk.symm, by linarith⟩
      -- a piece with excess `α` on `a` and `e`
      have piece : ∀ e e' : N, (e = k ∧ e' = l ∨ e = l ∧ e' = k) → ∀ α : ℝ, γ < α →
          y e' < m v e' → y j + y e' < v univ - m v a - m v e - 2 * α →
          ∀ r : N, (r = e ∨ r = a) → (r ≠ e → y e < m v e + α) → (r = e → y a < m v a + α) →
          ∃ x ∈ W v a J σ, Dominates v x y := by
        intro e e' ee α γα ym room r hr ye hr'
        obtain ⟨ae, ae', je, je', ne, K', se⟩ := names e e' ee
        have α0 : 0 ≤ α := by linarith
        have wa := vaj j jJ
        have top : v univ - m v a - m v e - 2 * α ≤ m v j + m v e' := by linarith
        obtain ⟨xb, xe', b1, b2, e1, e2, sm⟩ := fill (y j) (y e') (m v j) (m v e') _ yjm ym room top
        obtain ⟨x, xI, xa', xb', xe1, xe2⟩ := mk4 (v := v) h4 aj ae ae' je je' ne
          (m v a + α) xb (m v e + α) xe' (by linarith [m0 a]) (by linarith [yi.1 j])
          (by linarith [m0 e]) (by linarith [yi.1 e']) (by linarith)
        have pr : Pairs v x := by
          have q1 : v {a, e} ≤ m v e := by rw [pair_comm]; exact anb e a ae.symm ae.symm
          have q2 : v {a, e'} ≤ m v a + α + y e' := by
            by_cases c : e' ∈ J
            · have := short' e' c
              linarith
            · have := h.cond a e' ae' fun z => c z.2
              linarith [yi.1 e']
          have q3 : v {j, e} ≤ m v e := by rw [pair_comm]; exact anb e j je.symm ae.symm
          have q4 := anb e e' ne ae.symm
          have q5 := yP j e' je'
          refine allPairs h4 aj ae ae' je je' ne ?_ ?_ ?_ ?_ ?_ ?_
          · rw [xa', xb']; linarith
          · rw [xa', xe1]; linarith [m0 a]
          · rw [xa', xe2]; linarith
          · rw [xb', xe1]; linarith [yi.1 j]
          · rw [xb', xe2]; linarith
          · rw [xe1, xe2]; linarith [yi.1 e']
        have mem : x ∈ Pset v := ⟨xI, a, e, e', j, ae, ae', aj, ne, je.symm, je'.symm,
          by rw [xa', xe1]; ring, by rw [xa']; linarith, by rw [xe2]; exact e2,
          by rw [xb']; exact b2, pr e' j je'.symm⟩
        refine viaTriple x (inP x mem pr) r ?_ fun i ir => ?_
        · rcases hr with p | p <;> rw [p]
          · rw [xe1]; linarith
          · rw [xa']; linarith
        · rcases mem4 h4 aj ae ae' je je' ne i with p | p | p | p <;> rw [p] at ir ⊢
          · rcases hr with q | q
            · rw [xa']; exact hr' q
            · exact absurd q.symm ir
          · rw [xb']; exact b1
          · rw [xe1]; exact ye (Ne.symm ir)
          · rw [xe2]; exact e1
      -- (i) an excess above `β`
      have case1 : ∀ e e' : N, (e = k ∧ e' = l ∨ e = l ∧ e' = k) → β < y e - m v e →
          ∃ x ∈ W v a J σ, Dominates v x y := by
        intro e e' ee hov
        obtain ⟨ae, ae', je, je', ne, K', se⟩ := names e e' ee
        have e'0 : y e' < m v e' := by
          have := yP a j aj
          linarith
        set α := (β + (β + (y e - m v e)) / 2) / 2 with hα
        have α1 : β < α := by rw [hα]; linarith
        have α2 : 2 * α < β + (y e - m v e) := by rw [hα]; linarith
        refine piece e e' ee α (by linarith) e'0 (by rw [hβ] at α2; linarith) e
          (Or.inl rfl) (fun c => absurd rfl c) fun _ => by rw [hβ] at α1; linarith
      by_cases c1 : β < y k - m v k
      · exact case1 k l (Or.inl ⟨rfl, rfl⟩) c1
      by_cases c2 : β < y l - m v l
      · exact case1 l k (Or.inr ⟨rfl, rfl⟩) c2
      push Not at c1 c2
      have le_β : ∀ i, i ≠ a → y i - m v i ≤ β := by
        intro i ia
        rcases mem4 h4 aj ak al jk jl kl i with g | g | g | g
        · exact absurd g ia
        · rw [g]; linarith
        · rw [g]; exact c1
        · rw [g]; exact c2
      -- (ii) a tight violated pair
      by_cases tight : ∃ i ∈ J, y a + y i = v {a, i}
      · obtain ⟨i, iJ, e⟩ := tight
        exact absurd (inF i iJ y ⟨yi, yP, e, β0.le, fun z za _ => le_β z za⟩) hn
      push Not at tight
      have gt : ∀ i ∈ J, v {a, i} < y a + y i := fun i iJ =>
        lt_of_le_of_ne (yP a i (aJ i iJ)) (Ne.symm (tight i iJ))
      -- (iii)
      have case3 : ∀ e e' : N, (e = k ∧ e' = l ∨ e = l ∧ e' = k) → y e' - m v e' ≤ y e - m v e →
          ∃ x ∈ W v a J σ, Dominates v x y := by
        intro e e' ee ord
        obtain ⟨ae, ae', je, je', ne, K', se⟩ := names e e' ee
        have gj := gt j jJ
        have sum0 : (y e - m v e) + (y e' - m v e') ≤ 0 := by linarith
        have eβ : y e - m v e ≤ β := le_β e ae.symm
        by_cases low' : y e - m v e < γ
        swap
        · push Not at low'
          have e'0 : y e' < m v e' := by linarith
          rcases eβ.eq_or_lt with q | q
          · refine absurd (inP y ?_ yP) hn
            exact ⟨yi, a, e, e', j, ae, ae', aj, ne, je.symm, je'.symm, q.symm, β0.le, e'0.le,
              yjm.le, yP e' j je'.symm⟩
          set α := (y e - m v e + (β + (y e - m v e)) / 2) / 2 with hα
          have α1 : y e - m v e < α := by rw [hα]; linarith
          have α2 : 2 * α < β + (y e - m v e) := by rw [hα]; linarith
          exact piece e e' ee α (by linarith) e'0 (by rw [hβ] at α2; linarith) a
            (Or.inr rfl) (fun _ => by linarith) fun q => absurd q ae
        set g := y a + y j - v {a, j} with hg
        have g0 : 0 < g := by rw [hg]; linarith
        set μ := if y e - m v e < 0 then -(y e - m v e) else γ with hμ
        have μ0 : 0 < μ := by rw [hμ]; split_ifs <;> linarith
        set ε := min (min g (γ - (y e - m v e))) (min μ γ) / 3 with hε
        have ε0 : 0 < ε := div_pos (lt_min (lt_min g0 (by linarith)) (lt_min μ0 γ0)) (by norm_num)
        have m1 := min_le_left (min g (γ - (y e - m v e))) (min μ γ)
        have m2 := min_le_right (min g (γ - (y e - m v e))) (min μ γ)
        have εg : 3 * ε ≤ g := by
          have := m1.trans (min_le_left _ _)
          rw [hε]; linarith
        have εe : 3 * ε ≤ γ - (y e - m v e) := by
          have := m1.trans (min_le_right _ _)
          rw [hε]; linarith
        have εμ : 3 * ε ≤ μ := by
          have := m2.trans (min_le_left _ _)
          rw [hε]; linarith
        have εγ : 3 * ε ≤ γ := by
          have := m2.trans (min_le_right _ _)
          rw [hε]; linarith
        obtain ⟨xe, xe', k1, k2, k3, k4, k5, sm⟩ : ∃ xe xe' : ℝ, y e + ε ≤ xe ∧ xe ≤ m v e + γ - ε ∧
            y e' + ε ≤ xe' ∧ xe' ≤ m v e' ∧ xe - m v e ≤ γ - ε ∧ xe + xe' = v univ - v {a, j} := by
          have tot : v univ - v {a, j} = y e + y e' + g := by rw [hg]; linarith
          by_cases neg : y e - m v e < 0
          · rw [hμ, if_pos neg] at εμ
            obtain ⟨z1, z2, a1, a2, a3, a4, a5⟩ := fill (y e + ε) (y e' + ε) (m v e) (m v e')
              (v univ - v {a, j}) (by linarith) (by linarith) (by linarith) (by linarith)
            exact ⟨z1, z2, a1.le, by linarith, a3.le, a4, by linarith, a5⟩
          · push Not at neg
            exact ⟨y e + ε, v univ - v {a, j} - (y e + ε), le_rfl, by linarith, by linarith,
              by linarith, by linarith, by ring⟩
        have xa0 : 0 ≤ m v a + γ - ε := by linarith [m0 a]
        obtain ⟨x, xI, xa', xb', xe1, xe2⟩ := mk4 (v := v) h4 aj ae ae' je je' ne
          (m v a + γ - ε) (y j + ε) xe xe' xa0 (by linarith [yi.1 j]) (by linarith [yi.1 e])
          (by linarith [yi.1 e']) (by rw [hγ]; linarith)
        have wae : ∀ i z : _, a ≠ i → y i + ε ≤ z → v {a, i} ≤ m v a + γ - ε + z := by
          intro i z ai hz
          by_cases c : i ∈ J
          · have := short' i c
            linarith
          · have := h.cond a i ai fun z => c z.2
            linarith [yi.1 i]
        have pr : Pairs v x := by
          have q1 := wae e xe ae k1
          have q2 := wae e' xe' ae' k3
          have q3 := yP j e je
          have q4 := yP j e' je'
          have q5 := yP e e' ne
          refine allPairs h4 aj ae ae' je je' ne ?_ ?_ ?_ ?_ ?_ ?_
          · rw [xa', xb', hγ]; linarith
          · rw [xa', xe1]; exact q1
          · rw [xa', xe2]; exact q2
          · rw [xb', xe1]; linarith
          · rw [xb', xe2]; linarith
          · rw [xe1, xe2]; linarith
        have mem : x ∈ Fset v a j := by
          refine ⟨xI, pr, by rw [xa', xb', hγ]; ring, by rw [xa']; linarith, fun i ia ij => ?_⟩
          rcases mem4 h4 aj ae ae' je je' ne i with p | p | p | p
          · exact absurd p ia
          · exact absurd p ij
          · rw [p, xe1, xa']; linarith
          · rw [p, xe2, xa']; linarith
        refine viaTriple x (inF j jJ x mem) a (by rw [xa']; linarith) fun i ia => ?_
        rcases mem4 h4 aj ae ae' je je' ne i with p | p | p | p <;> rw [p] at ia ⊢
        · exact absurd rfl ia
        · rw [xb']; linarith
        · rw [xe1]; linarith
        · rw [xe2]; linarith
      rcases le_total (y l - m v l) (y k - m v k) with c | c
      · exact case3 k l (Or.inl ⟨rfl, rfl⟩) c
      · exact case3 l k (Or.inr ⟨rfl, rfl⟩) c

end VNM.FourG

#print axioms VNM.FourG.theoremG4
