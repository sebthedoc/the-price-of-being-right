import StableSets

/-!
FOURPLAYER-frozen-v4, Theorem D: an explicit stable set for every four-player game with condition (a).
Full superadditivity is not assumed; see `Hyp`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.FourD

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ)

def q : ℝ := v univ
def m (i : N) : ℝ := v univ - v (univ.erase i)
/-- `e = q - m(N)`. -/
def E : ℝ := v univ - ∑ i, m v i
noncomputable def f (k : N) : ℝ := (∑ j ∈ univ.erase k, v {j, k} - v univ) / 2

/-- The hypotheses used. -/
structure Hyp : Prop where
  single : ∀ i, v {i} = 0
  nonneg : ∀ i j, i ≠ j → 0 ≤ v {i, j}
  /-- a pair is worth at most each triple containing it -/
  mono : ∀ i j r, i ≠ j → r ≠ i → r ≠ j → v {i, j} ≤ v (univ.erase r)
  /-- condition (a) -/
  a : ∀ i j, i ≠ j → v {i, j} ≤ m v i

/-- Payoffs: non-negative with total `v N`. -/
def Imp (x : N → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = v univ

def Pairs (x : N → ℝ) : Prop := ∀ i j, i ≠ j → v {i, j} ≤ x i + x j

def Cset : Set (N → ℝ) := {x | Imp v x ∧ (∀ i, x i ≤ m v i) ∧ Pairs v x}

/-- The equal-excess piece with non-excess pair `kl`. -/
def Pset : Set (N → ℝ) :=
  {x | Imp v x ∧ ∃ i j k l : N, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    x i - m v i = x j - m v j ∧ 0 ≤ x i - m v i ∧ x k ≤ m v k ∧ x l ≤ m v l ∧
    v {k, l} ≤ x k + x l}

def Bset : Set (N → ℝ) :=
  {x | Imp v x ∧ (∀ i, m v i ≤ x i) ∧ ∃ p : N → N, (∀ i, p (p i) = i) ∧ (∀ i, p i ≠ i) ∧
    ∀ i, x (p i) - m v (p i) = x i - m v i}

/-- The segment of player `k` with partner `σ`. -/
noncomputable def seg (k σ : N) (s : ℝ) : N → ℝ := fun i =>
  if i = k then f v k - s else if i = σ then v {k, σ} - f v k + s else v {i, k} - f v k

def Sset (σ : N → N) : Set (N → ℝ) :=
  {x | ∃ k s, 0 < f v k ∧ 0 ≤ s ∧ s ≤ f v k ∧ x = seg v k (σ k) s}

/-- The set of Theorem D; `σ` chooses the partners. -/
def W (σ : N → N) : Set (N → ℝ) := Cset v ∪ Pset v ∪ Bset v ∪ Sset v σ

variable {v}

lemma four (h4 : Fintype.card N = 4) {a b c d : N} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : (univ : Finset N) = {a, b, c, d} := by
  refine (eq_univ_of_card _ ?_).symm
  rw [h4, card_insert_of_notMem, card_insert_of_notMem, card_pair cd]
  all_goals simp [*]

lemma sum4 (h4 : Fintype.card N = 4) {a b c d : N} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (g : N → ℝ) : ∑ i, g i = g a + g b + g c + g d := by
  rw [four h4 ab ac ad bc bd cd, sum_insert, sum_insert, sum_pair cd]
  · ring
  all_goals simp [*]

lemma mem4 (h4 : Fintype.card N = 4) {a b c d : N} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (i : N) : i = a ∨ i = b ∨ i = c ∨ i = d := by
  have := mem_univ i
  rw [four h4 ab ac ad bc bd cd] at this
  simpa using this

lemma two_more (h4 : Fintype.card N = 4) {a b : N} (ab : a ≠ b) :
    ∃ c d, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨c, d, cd, h⟩ := card_eq_two.1
    (show (({a, b} : Finset N)ᶜ).card = 2 by rw [card_compl, h4, card_pair ab])
  have mm : ∀ x ∈ ({c, d} : Finset N), a ≠ x ∧ b ≠ x := fun x hx => by
    rw [← h, mem_compl, mem_insert, mem_singleton, not_or] at hx
    exact ⟨fun e => hx.1 e.symm, fun e => hx.2 e.symm⟩
  exact ⟨c, d, (mm c (by simp)).1, (mm d (by simp)).1, (mm c (by simp)).2, (mm d (by simp)).2, cd⟩

lemma three_more (h4 : Fintype.card N = 4) (a : N) :
    ∃ b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨b, -, ba⟩ := exists_mem_ne (show 1 < (univ : Finset N).card by
    rw [card_univ]; omega) a
  obtain ⟨c, d, h⟩ := two_more h4 ba.symm
  exact ⟨b, c, d, ba.symm, h⟩

/-- Order four players by a function. -/
lemma sorted (h4 : Fintype.card N = 4) (g : N → ℝ) : ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧
    b ≠ d ∧ c ≠ d ∧ g a ≤ g b ∧ g b ≤ g c ∧ g c ≤ g d := by
  have pick : ∀ S : Finset N, S.Nonempty → ∃ a ∈ S, ∀ b ∈ S, g a ≤ g b := fun S h =>
    exists_min_image S g h
  obtain ⟨a, -, ha⟩ := pick univ (card_pos.1 (by rw [card_univ]; omega))
  have c1 : (univ.erase a).card = 3 := by rw [card_erase_of_mem (mem_univ a), card_univ, h4]
  obtain ⟨b, bm, hb⟩ := pick (univ.erase a) (card_pos.1 (by omega))
  have c2 : ((univ.erase a).erase b).card = 2 := by rw [card_erase_of_mem bm, c1]
  obtain ⟨c, cm, hc⟩ := pick ((univ.erase a).erase b) (card_pos.1 (by omega))
  have c3 : (((univ.erase a).erase b).erase c).card = 1 := by rw [card_erase_of_mem cm, c2]
  obtain ⟨d, hd⟩ := card_eq_one.1 c3
  have dm : d ∈ ((univ.erase a).erase b).erase c := hd ▸ mem_singleton_self d
  have dc := (mem_erase.1 dm).1
  have dm2 := (mem_erase.1 dm).2
  have db := (mem_erase.1 dm2).1
  have dm1 := (mem_erase.1 dm2).2
  have da := (mem_erase.1 dm1).1
  have cb := (mem_erase.1 cm).1
  have cm1 := (mem_erase.1 cm).2
  have ca := (mem_erase.1 cm1).1
  have ba := (mem_erase.1 bm).1
  exact ⟨a, b, c, d, ba.symm, ca.symm, da.symm, cb.symm, db.symm, dc.symm,
    ha b (mem_univ _), hb c cm1, hc d dm2⟩

lemma E_eq (h4 : Fintype.card N = 4) {a b c d : N} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) {x : N → ℝ} (hx : ∑ i, x i = v univ) :
    (x a - m v a) + (x b - m v b) + (x c - m v c) + (x d - m v d) = E v := by
  rw [sum4 h4 ab ac ad bc bd cd] at hx
  rw [E, sum4 h4 ab ac ad bc bd cd]
  linarith

/-- A point of `B`: two players of each class together have excess `e / 2`. -/
lemma cross (h4 : Fintype.card N = 4) {x : N → ℝ} {p : N → N} (pp : ∀ i, p (p i) = i)
    (pne : ∀ i, p i ≠ i) (eq : ∀ i, x (p i) - m v (p i) = x i - m v i)
    (hx : ∑ i, x i = v univ) {g h : N} (gh : g ≠ h) (hp : h ≠ p g) :
    (x g - m v g) + (x h - m v h) = E v / 2 := by
  have inj : p g ≠ p h := fun c => gh (by rw [← pp g, c, pp])
  have gph : g ≠ p h := fun c => hp (by rw [c, pp])
  have := E_eq (v := v) h4 (a := g) (b := p g) (c := h) (d := p h) (pne g).symm gh gph
    hp.symm inj (pne h).symm hx
  rw [eq g, eq h] at this
  linarith

/-- The involution exchanging `a, b` and `c, d`. -/
lemma pairing (h4 : Fintype.card N = 4) {a b c d : N} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) {g : N → ℝ} (h1 : g a = g b) (h2 : g c = g d) :
    ∃ p : N → N, (∀ i, p (p i) = i) ∧ (∀ i, p i ≠ i) ∧ ∀ i, g (p i) = g i := by
  set p : N → N := fun i => if i = a then b else if i = b then a else if i = c then d else c with hp
  have pa : p a = b := by simp [hp]
  have pb : p b = a := by simp [hp, ab.symm]
  have pc : p c = d := by simp [hp, ac.symm, bc.symm]
  have pd : p d = c := by simp [hp, ad.symm, bd.symm, cd.symm]
  have all := mem4 h4 ab ac ad bc bd cd
  refine ⟨p, fun i => ?_, fun i => ?_, fun i => ?_⟩
  all_goals rcases all i with e | e | e | e <;> rw [e]
  · rw [pa, pb]
  · rw [pb, pa]
  · rw [pc, pd]
  · rw [pd, pc]
  · rw [pa]; exact ab.symm
  · rw [pb]; exact ab
  · rw [pc]; exact cd.symm
  · rw [pd]; exact cd
  · rw [pa, h1]
  · rw [pb, h1]
  · rw [pc, h2]
  · rw [pd, h2]

set_option maxHeartbeats 3000000 in
/-- **Theorem D**. -/
theorem theoremD (h4 : Fintype.card N = 4) (h : Hyp v) (σ : N → N) (hσ : ∀ k, σ k ≠ k) :
    IsStable v (W v σ) := by
  -- basic facts
  have m0 : ∀ i : N, 0 ≤ m v i := fun i => by
    obtain ⟨b, -, -, ib, -⟩ := three_more h4 i
    exact le_trans (h.nonneg i b ib) (h.a i b ib)
  have am : ∀ i j : N, i ≠ j → v {i, j} ≤ m v j := fun i j ij => by
    rw [pair_comm]; exact h.a j i ij.symm
  have compl : ∀ a b c d : N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      v {a, b} + v {c, d} ≤ v univ := fun a b c d ab ac ad bc bd cd => by
    have h1 := h.a a b ab
    have h2 := h.mono c d a cd ac ad
    unfold m at h1; linarith
  have esum : ∀ k a b c : N, k ≠ a → k ≠ b → k ≠ c → a ≠ b → a ≠ c → b ≠ c →
      ∑ j ∈ univ.erase k, v {j, k} = v {a, k} + v {b, k} + v {c, k} := by
    intro k a b c ka kb kc ab ac bc
    have : univ.erase k = {a, b, c} := by
      rw [four h4 ka kb kc ab ac bc, erase_insert (by simp [ka, kb, kc])]
    rw [this, sum_insert (by simp [ab, ac]), sum_pair bc, add_assoc]
  have feq : ∀ k a b c : N, k ≠ a → k ≠ b → k ≠ c → a ≠ b → a ≠ c → b ≠ c →
      2 * f v k = v {a, k} + v {b, k} + v {c, k} - v univ := fun k a b c ka kb kc ab ac bc => by
    unfold f; rw [esum k a b c ka kb kc ab ac bc]; ring
  -- Fact 2
  have f_half : ∀ k j : N, j ≠ k → f v k ≤ v {j, k} / 2 := by
    intro k j jk
    obtain ⟨a, b, ka, kb, ja, jb, ab⟩ := two_more h4 jk.symm
    have h1 := feq k j a b jk.symm ka kb ja jb ab
    have h2 := h.a a k ka.symm
    have h3 := h.mono b k a kb.symm ab ka.symm
    unfold m at h2; linarith
  have f_two : ∀ g k : N, g ≠ k → f v g + f v k ≤ v {g, k} := by
    intro g k gk
    obtain ⟨a, b, ga, gb, ka, kb, ab⟩ := two_more h4 gk
    have h1 := feq g k a b gk ga gb ka kb ab
    have h2 := feq k g a b gk.symm ka kb ga gb ab
    have h3 := compl a g k b ga.symm ka.symm ab gk gb kb
    have h5 := compl b g k a gb.symm kb.symm ab.symm gk ga ka
    rw [pair_comm k g] at h1
    rw [pair_comm k b] at h3
    rw [pair_comm k a] at h5
    linarith
  -- Fact 1
  have fact1 : ∀ x : N → ℝ, Imp v x → Pairs v x → ∀ k, f v k ≤ x k := by
    intro x hx hp k
    obtain ⟨a, b, c, ka, kb, kc, ab, ac, bc⟩ := three_more h4 k
    have h1 := feq k a b c ka kb kc ab ac bc
    have h2 := hx.2
    rw [sum4 h4 ka kb kc ab ac bc] at h2
    linarith [hp a k ka.symm, hp b k kb.symm, hp c k kc.symm]
  -- Fact 4
  have pairsC : ∀ x ∈ Cset v, Pairs v x := fun x hx => hx.2.2
  have pairsM : ∀ x, x ∈ Cset v ∨ x ∈ Pset v ∨ x ∈ Bset v → Pairs v x := by
    rintro x (hx | hx | hx) g g' gg
    · exact hx.2.2 g g' gg
    · obtain ⟨hi, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, xk, xl, pkl⟩ := hx
      have big : ∀ a : N, a = i ∨ a = j → ∀ b, a ≠ b → v {a, b} ≤ x a + x b := by
        intro a ha b ab
        have : m v a ≤ x a := by
          rcases ha with e | e <;> rw [e] <;> linarith
        linarith [h.a a b ab, hi.1 b]
      have all := mem4 h4 ij ik il jk jl kl
      by_cases c1 : g = i ∨ g = j
      · exact big g c1 g' gg
      by_cases c2 : g' = i ∨ g' = j
      · have := big g' c2 g gg.symm
        rw [pair_comm]; linarith
      have m1 : g = k ∨ g = l := by
        rcases all g with e | e | e | e
        · exact absurd (Or.inl e) c1
        · exact absurd (Or.inr e) c1
        · exact Or.inl e
        · exact Or.inr e
      have m2 : g' = k ∨ g' = l := by
        rcases all g' with e | e | e | e
        · exact absurd (Or.inl e) c2
        · exact absurd (Or.inr e) c2
        · exact Or.inl e
        · exact Or.inr e
      rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;> rw [e1, e2] at gg ⊢
      · exact absurd rfl gg
      · exact pkl
      · rw [pair_comm]; linarith
      · exact absurd rfl gg
    · have : m v g ≤ x g := hx.2.1 g
      linarith [h.a g g' gg, hx.1.1 g']
  -- the segments
  have segv : ∀ k t : N, k ≠ t → ∀ s : ℝ, seg v k t s k = f v k - s ∧
      seg v k t s t = v {k, t} - f v k + s ∧
      ∀ j, j ≠ k → j ≠ t → seg v k t s j = v {j, k} - f v k := by
    intro k t kt s
    refine ⟨by simp [seg], by simp [seg, kt.symm], fun j jk jt => by simp [seg, jk, jt]⟩
  have segImp : ∀ k, ∀ s : ℝ, 0 < f v k → 0 ≤ s → s ≤ f v k →
      Imp v (seg v k (σ k) s) ∧ ∀ i, seg v k (σ k) s i ≤ m v i := by
    intro k s fp s0 s1
    have tk := hσ k
    obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm s
    obtain ⟨a, b, ka, kb, ta, tb, ab⟩ := two_more h4 tk.symm
    have sa := sj a ka.symm ta.symm
    have sb := sj b kb.symm tb.symm
    have h1 := feq k (σ k) a b tk.symm ka kb ta tb ab
    rw [pair_comm (σ k) k] at h1
    have ht := f_half k (σ k) tk
    rw [pair_comm (σ k) k] at ht
    have ha := f_half k a ka.symm
    have hb := f_half k b kb.symm
    have mk := h.a k (σ k) tk.symm
    have mt := am k (σ k) tk.symm
    have ma := h.a a k ka.symm
    have mb := h.a b k kb.symm
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · rcases mem4 h4 tk.symm ka kb ta tb ab i with e | e | e | e <;> rw [e]
      · rw [sk]; linarith
      · rw [st]; linarith [h.nonneg k (σ k) tk.symm]
      · rw [sa]; linarith [h.nonneg a k ka.symm]
      · rw [sb]; linarith [h.nonneg b k kb.symm]
    · rw [sum4 h4 tk.symm ka kb ta tb ab, sk, st, sa, sb]
      linarith
    · rcases mem4 h4 tk.symm ka kb ta tb ab i with e | e | e | e <;> rw [e]
      · rw [sk]; linarith
      · rw [st]; linarith
      · rw [sa]; linarith
      · rw [sb]; linarith
  -- pairs not containing `k`, and the pair with the partner, are satisfied
  have segPairs : ∀ k, ∀ s : ℝ, 0 ≤ s → ∀ g g' : N, g ≠ g' → g ≠ k → g' ≠ k →
      v {g, g'} ≤ seg v k (σ k) s g + seg v k (σ k) s g' := by
    intro k s s0 g g' gg gk g'k
    have tk := hσ k
    obtain ⟨-, st, sj⟩ := segv k (σ k) tk.symm s
    obtain ⟨a, ak, ag, ag'⟩ : ∃ a, a ≠ k ∧ a ≠ g ∧ a ≠ g' := by
      obtain ⟨c, d, gc, gd, g'c, g'd, cd⟩ := two_more h4 gg
      rcases mem4 h4 gg gc gd g'c g'd cd k with e | e | e | e
      · exact absurd e.symm gk
      · exact absurd e.symm g'k
      · exact ⟨d, e ▸ cd.symm, gd.symm, g'd.symm⟩
      · exact ⟨c, e ▸ cd, gc.symm, g'c.symm⟩
    have h1 := feq k g g' a gk.symm g'k.symm ak.symm gg ag.symm ag'.symm
    have h2 := compl g g' a k gg ag.symm gk ag'.symm g'k ak
    have low : ∀ j, j ≠ k → v {j, k} - f v k ≤ seg v k (σ k) s j := by
      intro j jk
      by_cases c : j = σ k
      · rw [c, st, pair_comm]; linarith
      · rw [sj j jk c]
    linarith [low g gk, low g' g'k]
  have segQ : ∀ k, 0 < f v k → seg v k (σ k) 0 ∈ Cset v := by
    intro k fp
    obtain ⟨hi, hm⟩ := segImp k 0 fp le_rfl fp.le
    refine ⟨hi, hm, fun g g' gg => ?_⟩
    have tk := hσ k
    obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm 0
    have withk : ∀ j, j ≠ k → v {k, j} ≤ seg v k (σ k) 0 k + seg v k (σ k) 0 j := by
      intro j jk
      rw [sk]
      by_cases c : j = σ k
      · rw [c, st]; linarith
      · rw [sj j jk c, pair_comm]; linarith
    by_cases gk : g = k
    · rw [gk]; exact withk g' fun e => gg (gk.trans e.symm)
    by_cases g'k : g' = k
    · rw [g'k, pair_comm, add_comm]; exact withk g gk
    exact segPairs k 0 le_rfl g g' gg gk g'k
  have inImp : ∀ x ∈ W v σ, Imp v x := by
    rintro x (((hx | hx) | hx) | ⟨k, s, fp, s0, s1, rfl⟩)
    · exact hx.1
    · exact hx.1
    · exact hx.1
    · exact (segImp k s fp s0 s1).1
  have split : ∀ x ∈ W v σ, (x ∈ Cset v ∨ x ∈ Pset v ∨ x ∈ Bset v) ∨
      ∃ k s, 0 < f v k ∧ 0 < s ∧ s ≤ f v k ∧ x = seg v k (σ k) s := by
    rintro x (((hx | hx) | hx) | ⟨k, s, fp, s0, s1, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inl (Or.inr (Or.inr hx))
    rcases s0.eq_or_lt with c | c
    · exact Or.inl (Or.inl (by rw [← c]; exact segQ k fp))
    · exact Or.inr ⟨k, s, fp, c, s1, rfl⟩
  -- dominance through a pair or a triple
  have asDom : ∀ x y : N → ℝ, Imp v x → Imp v y → Dominates v x y →
      (∃ g g', g ≠ g' ∧ x g + x g' ≤ v {g, g'} ∧ y g < x g ∧ y g' < x g') ∨
      (∃ r, m v r ≤ x r ∧ x r < y r ∧ ∀ i, i ≠ r → y i < x i) := by
    rintro x y hx hy ⟨S, ne, le, lt⟩
    have S4 : S.card ≤ 4 := h4 ▸ card_le_univ S
    have := ne.card_pos
    rcases (show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with c | c | c | c
    · obtain ⟨i, rfl⟩ := card_eq_one.1 c
      rw [sum_singleton, h.single] at le
      linarith [lt i (mem_singleton_self i), hy.1 i]
    · obtain ⟨g, g', gg, rfl⟩ := card_eq_two.1 c
      rw [sum_pair gg] at le
      exact Or.inl ⟨g, g', gg, le, lt g (by simp), lt g' (by simp)⟩
    · obtain ⟨r, hr⟩ := card_eq_one.1 (show Sᶜ.card = 1 by rw [card_compl]; omega)
      have Sr : S = univ.erase r := by rw [← compl_singleton, ← hr, compl_compl]
      have rS : r ∈ univ := mem_univ r
      have s1 := sum_erase_add univ x rS
      have s2 := sum_erase_add univ y rS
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
  have sub : W v σ ⊆ imputations v := fun x hx =>
    ⟨(inImp x hx).2, fun i => by rw [h.single]; exact (inImp x hx).1 i⟩
  apply isStable_of sub
  · -- internal stability
    intro x hx y hy hdom
    have xi := inImp x hx
    have yi := inImp y hy
    have dom := asDom x y xi yi hdom
    rcases split y hy with yM | ⟨k, s, fk, s0, s1, ey⟩
    swap
    · -- `y` on a segment
      have tk := hσ k
      obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm s
      have ym := (segImp k s fk s0.le s1).2
      rcases dom with ⟨g, g', gg, aff, lg, lg'⟩ | ⟨r, xr, lr, -⟩
      swap
      · have h1 := ym r
        rw [← ey] at h1
        linarith
      -- the violated pair contains `k` and not the partner
      obtain ⟨l, lk, lt, affk, gk, gl⟩ : ∃ l, l ≠ k ∧ l ≠ σ k ∧ x k + x l ≤ v {k, l} ∧
          y k < x k ∧ y l < x l := by
        have viol : y g + y g' < v {g, g'} := by linarith
        have hasK : g = k ∨ g' = k := by
          by_contra c
          rw [not_or] at c
          rw [ey] at viol
          exact absurd viol (not_lt.2 (segPairs k s s0.le g g' gg c.1 c.2))
        have partner : ∀ j, j ≠ k → j = σ k → y k + y j = v {k, j} := fun j _ e => by
          rw [ey, e, sk, st]; ring
        rcases hasK with e | e
        · have g'k : g' ≠ k := fun c => gg (e.trans c.symm)
          rw [e] at aff lg viol
          exact ⟨g', g'k, fun c => by linarith [partner g' g'k c], aff, lg, lg'⟩
        · have gk' : g ≠ k := fun c => gg (c.trans e.symm)
          rw [e, pair_comm, add_comm] at aff viol
          rw [e] at lg'
          exact ⟨g, gk', fun c => by linarith [partner g gk' c], aff, lg', lg⟩
      have yl : y l = v {l, k} - f v k := by rw [ey]; exact sj l lk lt
      have xk : x k < f v k := by rw [pair_comm] at affk; linarith
      rcases split x hx with xM | ⟨g0, r, fg, r0, r1, ex⟩
      · exact absurd (fact1 x xi (pairsM x xM) k) (not_le.2 xk)
      by_cases c : g0 = k
      · rw [c] at ex
        have : x l = y l := by
          rw [ex, ey, sj l lk lt]
          exact (segv k (σ k) tk.symm r).2.2 l lk lt
        linarith
      have tg := hσ g0
      obtain ⟨-, st', sj'⟩ := segv g0 (σ g0) tg.symm r
      have h1 := f_two g0 k c
      have : v {g0, k} - f v g0 ≤ x k := by
        rw [ex]
        by_cases c' : k = σ g0
        · rw [c', st']; linarith
        · rw [sj' k (Ne.symm c) c', pair_comm]
      linarith
    · have yP := pairsM y yM
      rcases dom with ⟨g, g', gg, aff, lg, lg'⟩ | ⟨r, xr, lr, above⟩
      · rcases split x hx with xM | ⟨k, s, fk, s0, s1, ex⟩
        · linarith [yP g g' gg]
        · linarith [yP g g' gg]
      rcases split x hx with xM | ⟨k, s, fk, s0, s1, ex⟩
      swap
      · -- `x` on a segment, `y` in the main part
        have tk := hσ k
        obtain ⟨sk, st, sj⟩ := segv k (σ k) tk.symm s
        have fm : f v k ≤ m v k := by
          have h1 := f_half k (σ k) tk
          have h2 := am (σ k) k tk
          linarith [h.nonneg (σ k) k tk]
        have rk : r ≠ k := fun c => by
          rw [c, ex, sk] at xr
          linarith
        have rt : r = σ k := by
          by_contra c
          rw [ex, sj r rk c] at xr
          have := h.a r k rk
          linarith
        have mt := am k (σ k) tk.symm
        rw [rt, ex, st] at xr
        have xk0 : x k = 0 := by rw [ex, sk]; linarith
        linarith [above k rk.symm, yi.1 k]
      rcases yM with yC | yP' | yB
      · linarith [yC.2.1 r]
      · -- `y` in a piece
        obtain ⟨-, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, yk, yl, pkl⟩ := yP'
        -- `r` is one of the excess pair; `j` is the other one
        obtain ⟨j', rj, ey, β0, rk, rl, j'k, j'l⟩ : ∃ j', r ≠ j' ∧
            y j' - m v j' = y r - m v r ∧ 0 < y r - m v r ∧ r ≠ k ∧ r ≠ l ∧ j' ≠ k ∧ j' ≠ l := by
          rcases mem4 h4 ij ik il jk jl kl r with e | e | e | e
          · exact ⟨j, e ▸ ij, by rw [e, eq], by linarith, e ▸ ik, e ▸ il, jk, jl⟩
          · exact ⟨i, e ▸ ij.symm, by rw [e, eq], by linarith, e ▸ jk, e ▸ jl, ik, il⟩
          · rw [e] at lr xr; linarith
          · rw [e] at lr xr; linarith
        have xj := above j' rj.symm
        rcases xM with xC | xP | xB
        · linarith [xC.2.1 j']
        swap
        · have s1 := E_eq (v := v) h4 rj rk rl j'k j'l kl yi.2
          have Ex : x j' - m v j' ≤ E v / 2 := by
            obtain ⟨-, xm, p, pp, pne, peq⟩ := xB
            obtain ⟨c, -, -, jc, -⟩ := three_more h4 j'
            obtain ⟨d, jd, dp⟩ : ∃ d, j' ≠ d ∧ d ≠ p j' := by
              obtain ⟨c, d, jc', jd', pc, pd, cd⟩ := two_more h4 (pne j').symm
              exact ⟨c, jc', pc.symm⟩
            have := cross (v := v) h4 pp pne peq xi.2 jd dp
            linarith [xm d]
          linarith [show m v k + (y k - m v k) = y k by ring]
        obtain ⟨-, i1, j1, k1, l1, ij1, ik1, il1, jk1, jl1, kl1, eq1, ex1, xk1, xl1, -⟩ := xP
        have αβ : y r - m v r < x j' - m v j' := by linarith
        have j'ex : j' = i1 ∨ j' = j1 := by
          rcases mem4 h4 ij1 ik1 il1 jk1 jl1 kl1 j' with e | e | e | e
          · exact Or.inl e
          · exact Or.inr e
          · rw [e] at αβ; rw [← e] at xk1; linarith
          · rw [e] at αβ; rw [← e] at xl1; linarith
        -- the excess pair of `x`
        obtain ⟨c, j'c, cα, ninot⟩ : ∃ c, j' ≠ c ∧ x c - m v c = x j' - m v j' ∧
            (r = c → False) := by
          rcases j'ex with e | e
          · refine ⟨j1, e ▸ ij1, by rw [e, eq1], fun a => ?_⟩
            have : x r - m v r = x j' - m v j' := by rw [a, e, eq1]
            linarith
          · refine ⟨i1, e ▸ ij1.symm, by rw [e, eq1], fun a => ?_⟩
            have : x r - m v r = x j' - m v j' := by rw [a, e, eq1]
            linarith
        have xr0 : x r - m v r = 0 := by
          have : x r - m v r ≤ 0 := by
            rcases mem4 h4 ij1 ik1 il1 jk1 jl1 kl1 r with e | e | e | e
            · have : x r - m v r = x j' - m v j' := by
                rcases j'ex with a | a
                · rw [e, a]
                · rw [e, a, eq1]
              linarith
            · have : x r - m v r = x j' - m v j' := by
                rcases j'ex with a | a
                · rw [e, a, eq1]
                · rw [e, a]
              linarith
            · rw [e]; linarith
            · rw [e]; linarith
          linarith
        have cr : c ≠ r := fun a => ninot a.symm
        have ckl : c = k ∨ c = l := by
          rcases mem4 h4 rj rk rl j'k j'l kl c with e | e | e | e
          · exact absurd e cr
          · exact absurd e j'c.symm
          · exact Or.inl e
          · exact Or.inr e
        obtain ⟨d, rd, j'd, cd, yc⟩ : ∃ d, r ≠ d ∧ j' ≠ d ∧ c ≠ d ∧ y c ≤ m v c := by
          rcases ckl with e | e
          · exact ⟨l, rl, j'l, e ▸ kl, e ▸ yk⟩
          · exact ⟨k, rk, j'k, e ▸ kl.symm, e ▸ yl⟩
        have s1 := E_eq (v := v) h4 rj cr.symm rd j'c j'd cd xi.2
        have s2 := E_eq (v := v) h4 rj cr.symm rd j'c j'd cd yi.2
        have xd := above d rd.symm
        linarith
      · -- `y` in `B`
        obtain ⟨-, ym, p, pp, pne, peq⟩ := yB
        have epos : 0 < E v := by
          obtain ⟨a, b, c, ra, rb, rc, ab, ac, bc⟩ := three_more h4 r
          have := E_eq (v := v) h4 ra rb rc ab ac bc yi.2
          linarith [ym a, ym b, ym c]
        rcases xM with xC | xP | xB
        · have s1 : ∑ i, x i ≤ ∑ i, m v i := sum_le_sum fun i _ => xC.2.1 i
          rw [xi.2] at s1
          unfold E at epos; linarith
        · obtain ⟨-, i1, j1, k1, l1, ij1, ik1, il1, jk1, jl1, kl1, eq1, ex1, xk1, xl1, -⟩ := xP
          obtain ⟨z, zr, zm⟩ : ∃ z, z ≠ r ∧ x z ≤ m v z := by
            by_cases c : k1 = r
            · exact ⟨l1, fun a => kl1 (c.trans a.symm), xl1⟩
            · exact ⟨k1, c, xk1⟩
          linarith [above z zr, ym z]
        obtain ⟨-, -, px, ppx, pnx, peqx⟩ := xB
        obtain ⟨α, β, γ, rα, rβ, rγ, αβ, αγ, βγ⟩ := three_more h4 r
        -- `α` is the `x`-partner of `r`
        obtain ⟨α', β', γ', a1, a2, a3, a4, a5, a6, ea⟩ : ∃ α' β' γ' : N, r ≠ α' ∧ r ≠ β' ∧
            r ≠ γ' ∧ α' ≠ β' ∧ α' ≠ γ' ∧ β' ≠ γ' ∧ α' = px r := by
          have pr := pnx r
          rcases mem4 h4 rα rβ rγ αβ αγ βγ (px r) with e | e | e | e
          · exact absurd e pr
          · exact ⟨α, β, γ, rα, rβ, rγ, αβ, αγ, βγ, e.symm⟩
          · exact ⟨β, α, γ, rβ, rα, rγ, αβ.symm, βγ, αγ, e.symm⟩
          · exact ⟨γ, α, β, rγ, rα, rβ, αγ.symm, βγ.symm, αβ, e.symm⟩
        obtain ⟨g, αg, gr, gpy⟩ : ∃ g, α' ≠ g ∧ r ≠ g ∧ g ≠ p α' := by
          by_cases c : β' = p α'
          · exact ⟨γ', a5, a3, fun d => a6 (c.trans d.symm)⟩
          · exact ⟨β', a4, a2, c⟩
        have gpx : g ≠ px α' := by
          rw [ea, ppx]; exact gr.symm
        have s1 := cross (v := v) h4 ppx pnx peqx xi.2 αg gpx
        have s2 := cross (v := v) h4 pp pne peq yi.2 αg gpy
        linarith [above α' a1.symm, above g gr.symm]
  · -- external stability
    intro y hyI hn
    have yi : Imp v y := ⟨fun i => h.single i ▸ hyI.2 i, hyI.1⟩
    have viaPair : ∀ x ∈ W v σ, ∀ g g' : N, g ≠ g' → x g + x g' ≤ v {g, g'} → y g < x g →
        y g' < x g' → ∃ x ∈ W v σ, Dominates v x y := by
      intro x hx g g' gg aff a b
      refine ⟨x, hx, {g, g'}, insert_nonempty _ _, by rw [sum_pair gg]; exact aff, fun i hi => ?_⟩
      rcases mem_insert.1 hi with e | e
      · rw [e]; exact a
      · rw [mem_singleton.1 e]; exact b
    have viaTriple : ∀ x ∈ W v σ, ∀ r : N, m v r ≤ x r → (∀ i, i ≠ r → y i < x i) →
        ∃ x ∈ W v σ, Dominates v x y := by
      intro x hx r xr lt
      have c3 : (univ.erase r).card = 3 := by rw [card_erase_of_mem (mem_univ r), card_univ, h4]
      refine ⟨x, hx, univ.erase r, card_pos.1 (by omega), ?_,
        fun i hi => lt i (mem_erase.1 hi).1⟩
      have s1 := sum_erase_add univ x (mem_univ r)
      rw [(inImp x hx).2] at s1
      unfold m at xr; linarith
    have inC : ∀ x ∈ Cset v, x ∈ W v σ := fun x hx => Or.inl (Or.inl (Or.inl hx))
    have inP : ∀ x ∈ Pset v, x ∈ W v σ := fun x hx => Or.inl (Or.inl (Or.inr hx))
    have inB : ∀ x ∈ Bset v, x ∈ W v σ := fun x hx => Or.inl (Or.inr hx)
    -- a point given by four coordinates
    have mk4 : ∀ a b c d : N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ xa xb xc xd : ℝ, 0 ≤ xa → 0 ≤ xb → 0 ≤ xc → 0 ≤ xd → xa + xb + xc + xd = v univ →
        ∃ x : N → ℝ, Imp v x ∧ x a = xa ∧ x b = xb ∧ x c = xc ∧ x d = xd := by
      intro a b c d ab ac ad bc bd cd xa xb xc xd h1 h2 h3 h5 sum
      set x : N → ℝ := fun i => if i = a then xa else if i = b then xb else if i = c then xc else xd
        with hx
      have ea : x a = xa := by simp [hx]
      have eb : x b = xb := by simp [hx, ab.symm]
      have ec : x c = xc := by simp [hx, ac.symm, bc.symm]
      have ed : x d = xd := by simp [hx, ad.symm, bd.symm, cd.symm]
      refine ⟨x, ⟨fun i => ?_, ?_⟩, ea, eb, ec, ed⟩
      · rcases mem4 h4 ab ac ad bc bd cd i with e | e | e | e <;> rw [e]
        · rw [ea]; exact h1
        · rw [eb]; exact h2
        · rw [ec]; exact h3
        · rw [ed]; exact h5
      · rw [sum4 h4 ab ac ad bc bd cd, ea, eb, ec, ed, sum]
    have allPairs : ∀ a b c d : N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ x : N → ℝ, v {a, b} ≤ x a + x b → v {a, c} ≤ x a + x c → v {a, d} ≤ x a + x d →
        v {b, c} ≤ x b + x c → v {b, d} ≤ x b + x d → v {c, d} ≤ x c + x d → Pairs v x := by
      intro a b c d ab ac ad bc bd cd x p1 p2 p3 p4 p5 p6 g g' gg
      rcases mem4 h4 ab ac ad bc bd cd g with e | e | e | e <;>
        rcases mem4 h4 ab ac ad bc bd cd g' with e' | e' | e' | e' <;> rw [e, e'] at gg ⊢ <;>
        first
          | exact absurd rfl gg
          | assumption
          | (rw [pair_comm, add_comm]; assumption)
    by_cases viol : ∃ g g' : N, g ≠ g' ∧ y g + y g' < v {g, g'}
    · -- Step 1
      obtain ⟨k, l, kl, lt⟩ := viol
      by_cases short : ∃ g, y g < f v g
      · obtain ⟨g, yg⟩ := short
        have fp : 0 < f v g := lt_of_le_of_lt (yi.1 g) yg
        have tg := hσ g
        set t := σ g with ht
        obtain ⟨a, b, ga, gb, ta, tb, ab⟩ := two_more h4 tg.symm
        have h1 := feq g t a b tg.symm ga gb ta tb ab
        have ysum := yi.2
        rw [sum4 h4 tg.symm ga gb ta tb ab] at ysum
        have Q := inC _ (segQ g fp)
        by_cases neg : ∃ j, j ≠ g ∧ y j < v {j, g} - f v g
        · obtain ⟨j, jg, yj⟩ := neg
          obtain ⟨sk, st, sj⟩ := segv g t tg.symm 0
          have Qj : v {j, g} - f v g = seg v g t 0 j := by
            by_cases c : j = t
            · rw [c, st, pair_comm]; ring
            · rw [sj j jg c]
          refine viaPair _ Q g j jg.symm ?_ (by rw [← ht, sk]; linarith) (by rw [← ht, ← Qj]; exact yj)
          rw [← ht, sk, ← Qj, pair_comm g j]; linarith
        push Not at neg
        have et := neg t tg
        have ea := neg a ga.symm
        have eb := neg b gb.symm
        set d := f v g - y g with hd
        have d0 : 0 < d := by linarith
        have d1 : d ≤ f v g := by linarith [yi.1 g]
        have tsum : (y t - (v {t, g} - f v g)) + (y a - (v {a, g} - f v g))
            + (y b - (v {b, g} - f v g)) = d := by
          rw [hd]; linarith
        by_cases exact0 : y a - (v {a, g} - f v g) = 0 ∧ y b - (v {b, g} - f v g) = 0
        · refine absurd ?_ hn
          refine Or.inr ⟨g, d, fp, d0.le, d1, funext fun i => ?_⟩
          obtain ⟨sk, st, sj⟩ := segv g t tg.symm d
          rw [← ht]
          rcases mem4 h4 tg.symm ga gb ta tb ab i with e | e | e | e <;> rw [e]
          · rw [sk, hd]; ring
          · rw [st, pair_comm g t]; linarith [exact0.1, exact0.2]
          · rw [sj a ga.symm ta.symm]; linarith [exact0.1]
          · rw [sj b gb.symm tb.symm]; linarith [exact0.2]
        have etd : y t - (v {t, g} - f v g) < d := by
          rcases not_and_or.1 exact0 with c | c
          · have := lt_of_le_of_ne (show 0 ≤ y a - (v {a, g} - f v g) by linarith) (Ne.symm c)
            linarith
          · have := lt_of_le_of_ne (show 0 ≤ y b - (v {b, g} - f v g) by linarith) (Ne.symm c)
            linarith
        set s := (y t - (v {t, g} - f v g) + d) / 2 with hs
        have s0 : 0 ≤ s := by rw [hs]; linarith
        have s1 : s ≤ f v g := by rw [hs]; linarith
        obtain ⟨sk, st, -⟩ := segv g t tg.symm s
        have mem : seg v g t s ∈ W v σ := Or.inr ⟨g, s, fp, s0, s1, by rw [← ht]⟩
        refine viaPair _ mem g t tg.symm (by rw [sk, st]; linarith) (by rw [sk, hs]; linarith) ?_
        rw [st, pair_comm g t, hs]; linarith
      push Not at short
      obtain ⟨i, j, ki, kj, li, lj, ij⟩ := two_more h4 kl
      set xk := y k + (v {k, l} - y k - y l) / 2 with hxk
      set xl := y l + (v {k, l} - y k - y l) / 2 with hxl
      have gk : y k < xk := by rw [hxk]; linarith
      have gl : y l < xl := by rw [hxl]; linarith
      have xkl : xk + xl = v {k, l} := by rw [hxk, hxl]; ring
      have xk0 : 0 ≤ xk := le_trans (yi.1 k) gk.le
      have xl0 : 0 ≤ xl := le_trans (yi.1 l) gl.le
      have xkm : xk ≤ m v k := by linarith [h.a k l kl]
      have xlm : xl ≤ m v l := by linarith [am k l kl]
      have wq : v {k, l} ≤ v univ := by
        have h1 := h.a k l kl
        have h2 := h.mono k l i kl ki.symm li.symm
        have h3 := h.mono i j k ij ki kj
        have h5 := h.nonneg i j ij
        unfold m at h1; linarith
      by_cases big : v {k, l} ≤ v univ - m v i - m v j
      · set β := (v univ - m v i - m v j - v {k, l}) / 2 with hβ
        have β0 : 0 ≤ β := by rw [hβ]; linarith
        obtain ⟨x, xI, ei, ej, ek, el⟩ := mk4 i j k l ij ki.symm li.symm kj.symm lj.symm kl
          (m v i + β) (m v j + β) xk xl (by linarith [m0 i]) (by linarith [m0 j]) xk0 xl0
          (by rw [hβ]; linarith)
        have mem : x ∈ Pset v := ⟨xI, i, j, k, l, ij, ki.symm, li.symm, kj.symm, lj.symm, kl,
          by rw [ei, ej]; ring, by rw [ei]; linarith, by rw [ek]; exact xkm,
          by rw [el]; exact xlm, by rw [ek, el, xkl]⟩
        exact viaPair x (inP x mem) k l kl (by rw [ek, el, xkl]) (by rw [ek]; exact gk)
          (by rw [el]; exact gl)
      push Not at big
      -- a core point over `kl`
      set Li := max 0 (max (v {i, k} - xk) (v {i, l} - xl)) with hLi
      set Lj := max 0 (max (v {j, k} - xk) (v {j, l} - xl)) with hLj
      have Lim : Li ≤ m v i := max_le (m0 i) (max_le (by linarith [h.a i k ki.symm])
        (by linarith [h.a i l li.symm]))
      have Ljm : Lj ≤ m v j := max_le (m0 j) (max_le (by linarith [h.a j k kj.symm])
        (by linarith [h.a j l lj.symm]))
      have one : ∀ a : N, a ≠ k → a ≠ l →
          v {a, k} - xk ≤ v univ - v {k, l} ∧ v {a, l} - xl ≤ v univ - v {k, l} := by
        intro a ak al
        have h1 := h.mono a k l ak al.symm kl.symm
        have h2 := h.a k l kl
        have h3 := h.mono a l k al ak.symm kl
        have h5 := am k l kl
        unfold m at h2 h5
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
        have pick : ∀ a : N, max 0 (max (v {a, k} - xk) (v {a, l} - xl)) = 0 ∨
            max 0 (max (v {a, k} - xk) (v {a, l} - xl)) = v {a, k} - xk ∨
            max 0 (max (v {a, k} - xk) (v {a, l} - xl)) = v {a, l} - xl := by
          intro a
          rcases max_choice (0:ℝ) (max (v {a, k} - xk) (v {a, l} - xl)) with c | c
          · exact Or.inl c
          rcases max_choice (v {a, k} - xk) (v {a, l} - xl) with d | d
          · exact Or.inr (Or.inl (c.trans d))
          · exact Or.inr (Or.inr (c.trans d))
        rcases pick i with a | a | a <;> rcases pick j with b | b | b <;>
          rw [← hLi] at a <;> rw [← hLj] at b <;> rw [a, b] <;>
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
      obtain ⟨x, xI, ei, ej, ek, el⟩ := mk4 i j k l ij ki.symm li.symm kj.symm lj.symm kl
        xi xj xk xl (le_trans Li0 xi1) (le_trans Lj0 xj1) xk0 xl0 (by rw [hxj]; linarith)
      have mem : x ∈ Cset v := by
        refine ⟨xI, fun a => ?_, ?_⟩
        · rcases mem4 h4 ij ki.symm li.symm kj.symm lj.symm kl a with e | e | e | e <;> rw [e]
          · rw [ei]; exact xim
          · rw [ej]; exact xjm
          · rw [ek]; exact xkm
          · rw [el]; exact xlm
        · have c1 := compl i j k l ij ki.symm li.symm kj.symm lj.symm kl
          refine allPairs i j k l ij ki.symm li.symm kj.symm lj.symm kl x ?_ ?_ ?_ ?_ ?_ ?_
          · rw [ei, ej, hxj]; linarith
          · rw [ei, ek]; linarith
          · rw [ei, el]; linarith
          · rw [ej, ek]; linarith
          · rw [ej, el]; linarith
          · rw [ek, el]; linarith
      exact viaPair x (inC x mem) k l kl (by rw [ek, el, xkl]) (by rw [ek]; exact gk)
        (by rw [el]; exact gl)
    -- Step 2
    have yP : Pairs v y := fun g g' gg => not_lt.1 fun c => viol ⟨g, g', gg, c⟩
    set u : N → ℝ := fun i => y i - m v i with hu
    have yu : ∀ i, y i = m v i + u i := fun i => by simp only [hu]; ring
    by_cases nonpos : ∀ i, u i ≤ 0
    · exact absurd (inC y ⟨yi, fun i => by linarith [nonpos i, yu i], yP⟩) hn
    by_cases nonneg : ∀ i, 0 ≤ u i
    · push Not at nonpos
      obtain ⟨p0, p0pos⟩ := nonpos
      obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, o1, o2, o3⟩ := sorted h4 u
      have su := E_eq (v := v) h4 ab ac ad bc bd cd yi.2
      change u a + u b + u c + u d = E v at su
      have epos : 0 < E v := by
        have h1 := nonneg a
        have h2 := nonneg b
        have h3 := nonneg c
        have h5 := nonneg d
        rcases mem4 h4 ab ac ad bc bd cd p0 with e | e | e | e <;> rw [e] at p0pos <;> linarith
      by_cases small : u a + u c < E v / 2
      · set t := (u c + (E v / 2 - u a)) / 2 with ht
        have t1 : u c < t := by rw [ht]; linarith
        have t2 : u a < E v / 2 - t := by rw [ht]; linarith
        have a0 := nonneg a
        have c0 := nonneg c
        obtain ⟨x, xI, ea, eb, ec, ed⟩ := mk4 a b c d ab ac ad bc bd cd
          (m v a + (E v / 2 - t)) (m v b + t) (m v c + t) (m v d + (E v / 2 - t))
          (by linarith [m0 a]) (by linarith [m0 b]) (by linarith [m0 c]) (by linarith [m0 d])
          (by
            have := sum4 h4 ab ac ad bc bd cd (m v)
            unfold E
            rw [this]; ring)
        have mem : x ∈ Bset v := by
          refine ⟨xI, fun i => ?_, pairing h4 (g := fun i => x i - m v i) ad ab ac bd.symm cd.symm bc ?_ ?_⟩
          · rcases mem4 h4 ab ac ad bc bd cd i with e | e | e | e <;> rw [e]
            · rw [ea]; linarith
            · rw [eb]; linarith
            · rw [ec]; linarith
            · rw [ed]; linarith
          · show x a - m v a = x d - m v d
            rw [ea, ed]; ring
          · show x b - m v b = x c - m v c
            rw [eb, ec]; ring
        refine viaTriple x (inB x mem) d (by rw [ed]; linarith) fun i id => ?_
        rcases mem4 h4 ab ac ad bc bd cd i with e | e | e | e
        · rw [e, ea, yu a]; linarith
        · rw [e, eb, yu b]; linarith
        · rw [e, ec, yu c]; linarith
        · exact absurd e id
      · refine absurd (inB y ⟨yi, fun i => by linarith [nonneg i, yu i], ?_⟩) hn
        have e1 : u a = u b := by linarith
        have e2 : u c = u d := by linarith
        exact pairing h4 ab ac ad bc bd cd e1 e2
    push Not at nonneg
    push Not at nonpos
    obtain ⟨n0, n0neg⟩ := nonneg
    set P := univ.filter (fun i => 0 < u i) with hP
    have memP : ∀ i, i ∈ P ↔ 0 < u i := fun i => by simp [hP]
    have Pne : P.Nonempty := by
      obtain ⟨p, pp⟩ := nonpos
      exact ⟨p, (memP p).2 pp⟩
    have P3 : P.card ≤ 3 := by
      have : P ⊆ univ.erase n0 := fun i hi => by
        refine mem_erase.2 ⟨fun c => ?_, mem_univ _⟩
        rw [c] at hi
        exact absurd ((memP n0).1 hi) (not_lt.2 n0neg.le)
      have := card_le_card this
      rwa [card_erase_of_mem (mem_univ _), card_univ, h4] at this
    have sumu : ∀ a b c d : N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        u a + u b + u c + u d = E v := fun a b c d ab ac ad bc bd cd =>
      E_eq (v := v) h4 ab ac ad bc bd cd yi.2
    have msum : ∀ a b c d : N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        m v a + m v b + m v c + m v d = v univ - E v := fun a b c d ab ac ad bc bd cd => by
      unfold E; rw [sum4 h4 ab ac ad bc bd cd]; ring
    have ynn : ∀ i, 0 ≤ m v i + u i := fun i => yu i ▸ yi.1 i
    -- two equal excesses `γ` on `a, b`; the two others raised by `δ`
    have raise : ∀ a b c d : N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → u c < 0 →
        u d < 0 → max (max (u b) 0) (E v / 2) < (u a + u b) / 2 →
        ∃ x ∈ W v σ, Dominates v x y := by
      intro a b c d ab ac ad bc bd cd uc ud room
      set M := max (max (u b) 0) (E v / 2) with hM
      set δ := min (min (-u c) (-u d)) ((u a + u b) / 2 - M) / 2 with hδ
      have δ0 : 0 < δ := div_pos (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
        (by norm_num)
      have δc : δ ≤ -u c := by
        have := min_le_left (min (-u c) (-u d)) ((u a + u b) / 2 - M)
        have := min_le_left (-u c) (-u d)
        linarith
      have δd : δ ≤ -u d := by
        have := min_le_left (min (-u c) (-u d)) ((u a + u b) / 2 - M)
        have := min_le_right (-u c) (-u d)
        linarith
      have δM : δ < (u a + u b) / 2 - M := by
        have := min_le_right (min (-u c) (-u d)) ((u a + u b) / 2 - M)
        linarith
      set γ := (u a + u b) / 2 - δ with hγ
      have Mb : u b ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have M0 : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have γb : u b < γ := by linarith
      have γ0 : 0 < γ := by linarith
      obtain ⟨x, xI, ea, eb, ec, ed⟩ := mk4 a b c d ab ac ad bc bd cd
        (m v a + γ) (m v b + γ) (m v c + u c + δ) (m v d + u d + δ)
        (by linarith [m0 a]) (by linarith [m0 b]) (by linarith [ynn c]) (by linarith [ynn d])
        (by
          have h1 := msum a b c d ab ac ad bc bd cd
          have h2 := sumu a b c d ab ac ad bc bd cd
          rw [hγ]; linarith)
      have mem : x ∈ Pset v := by
        refine ⟨xI, a, b, c, d, ab, ac, ad, bc, bd, cd, by rw [ea, eb]; ring,
          by rw [ea]; linarith, by rw [ec]; linarith, by rw [ed]; linarith, ?_⟩
        have := yP c d cd
        rw [yu c, yu d] at this
        rw [ec, ed]; linarith
      refine viaTriple x (inP x mem) a (by rw [ea]; linarith) fun i ia => ?_
      rcases mem4 h4 ab ac ad bc bd cd i with e | e | e | e
      · exact absurd e ia
      · rw [e, eb, yu b]; linarith
      · rw [e, ec, yu c]; linarith
      · rw [e, ed, yu d]; linarith
    -- excesses `(0, γ, γ, e - 2γ)` on `a, b, c, d`
    have shift : ∀ a b c d : N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∀ γ : ℝ,
        0 < γ → E v / 2 < γ → 2 * γ < E v - u d → u b < γ → u c < γ → ∀ r : N,
        r = a → ∃ x ∈ W v σ, Dominates v x y := by
      intro a b c d ab ac ad bc bd cd γ γ0 γe γd γb γc r _
      obtain ⟨x, xI, ea, eb, ec, ed⟩ := mk4 a b c d ab ac ad bc bd cd
        (m v a) (m v b + γ) (m v c + γ) (m v d + (E v - 2 * γ))
        (m0 a) (by linarith [m0 b]) (by linarith [m0 c]) (by linarith [ynn d])
        (by
          have := msum a b c d ab ac ad bc bd cd
          linarith)
      have mem : x ∈ Pset v := by
        refine ⟨xI, b, c, a, d, bc, ab.symm, bd, ac.symm, cd, ad, by rw [eb, ec]; ring,
          by rw [eb]; linarith, by rw [ea], by rw [ed]; linarith, ?_⟩
        rw [ea, ed]
        linarith [h.a a d ad, ynn d]
      refine viaTriple x (inP x mem) a (by rw [ea]) fun i ia => ?_
      rcases mem4 h4 ab ac ad bc bd cd i with e | e | e | e
      · exact absurd e ia
      · rw [e, eb, yu b]; linarith
      · rw [e, ec, yu c]; linarith
      · rw [e, ed, yu d]; linarith
    have := Pne.card_pos
    rcases (show P.card = 1 ∨ P.card = 2 ∨ P.card = 3 by omega) with c1 | c2 | c3
    · -- one positive excess
      obtain ⟨a, ha⟩ := card_eq_one.1 c1
      have apos : 0 < u a := (memP a).1 (ha ▸ mem_singleton_self a)
      have others : ∀ i, i ≠ a → u i ≤ 0 := fun i ia => not_lt.1 fun c => by
        have := (memP i).2 c
        rw [ha, mem_singleton] at this
        exact ia this
      have n0a : n0 ≠ a := fun c => by rw [c] at n0neg; linarith
      obtain ⟨s, t, an, as, ns, nt, st⟩ : ∃ s t, a ≠ s ∧ a ≠ t ∧ n0 ≠ s ∧ n0 ≠ t ∧ s ≠ t := by
        obtain ⟨s, t, h1, h2, h3, h5, h6⟩ := two_more h4 n0a.symm
        exact ⟨s, t, h1, h2, h3, h5, h6⟩
      have an0 := n0a.symm
      have us := others s an.symm
      have ut := others t as.symm
      have total := sumu a n0 s t an0 an as ns nt st
      by_cases zs : u s = 0
      · by_cases zt : u t = 0
        · -- two zeros
          set γ := (max 0 (E v / 2) + u a / 2) / 2 with hγ
          have room : max 0 (E v / 2) < u a / 2 := max_lt (by linarith) (by linarith)
          have m1 := le_max_left (0:ℝ) (E v / 2)
          have m2 := le_max_right (0:ℝ) (E v / 2)
          exact shift a s t n0 an as an0 st ns.symm nt.symm γ (by rw [hγ]; linarith)
            (by rw [hγ]; linarith) (by rw [hγ]; linarith) (by rw [hγ]; linarith)
            (by rw [hγ]; linarith) a rfl
        · have utn := lt_of_le_of_ne ut zt
          refine raise a s n0 t an an0 as ns.symm st nt n0neg utn ?_
          exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
      have usn := lt_of_le_of_ne us zs
      by_cases zt : u t = 0
      · refine raise a t n0 s as an0 an nt.symm st.symm ns n0neg usn ?_
        · exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
      have utn := lt_of_le_of_ne ut zt
      by_cases epos : 0 < E v
      · refine raise a n0 s t an0 an as ns nt st usn utn ?_
        exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
      -- a core point
      push Not at epos
      set g := u a / (u a - E v) with hg
      have den : 0 < u a - E v := by linarith
      have g0 : 0 < g := div_pos apos den
      have g1 : g ≤ 1 := (div_le_one den).2 (by linarith)
      have gden : g * (u a - E v) = u a := div_mul_cancel₀ _ den.ne'
      have neg : ∀ i, i ≠ a → u i < 0 := fun i ia => by
        rcases mem4 h4 an0 an as ns nt st i with e | e | e | e
        · exact absurd e ia
        · rw [e]; exact n0neg
        · rw [e]; exact usn
        · rw [e]; exact utn
      have bounds : ∀ i, i ≠ a → y i < m v i + u i * (1 - g) + 0 ∨ True := fun _ _ => Or.inr trivial
      have up : ∀ i, i ≠ a → u i < u i * (1 - g) ∧ u i * (1 - g) ≤ 0 := fun i ia => by
        have := neg i ia
        constructor
        · nlinarith
        · exact mul_nonpos_of_nonpos_of_nonneg this.le (by linarith)
      have u1 := up n0 n0a
      have u2 := up s an.symm
      have u3 := up t as.symm
      obtain ⟨x, xI, ea, eb, ec, ed⟩ := mk4 a n0 s t an0 an as ns nt st
        (m v a) (m v n0 + u n0 * (1 - g)) (m v s + u s * (1 - g)) (m v t + u t * (1 - g))
        (m0 a) (by linarith [ynn n0]) (by linarith [ynn s]) (by linarith [ynn t])
        (by
          have h1 := msum a n0 s t an0 an as ns nt st
          have h2 : u n0 + u s + u t = E v - u a := by linarith
          have h3 : (u n0 + u s + u t) * (1 - g) = E v := by
            rw [h2]; linear_combination gden
          linear_combination h1 + h3)
      have above : ∀ i, i ≠ a → y i < x i ∧ x i ≤ m v i := by
        intro i ia
        rcases mem4 h4 an0 an as ns nt st i with e | e | e | e
        · exact absurd e ia
        · rw [e, eb, yu n0]; constructor <;> linarith
        · rw [e, ec, yu s]; constructor <;> linarith
        · rw [e, ed, yu t]; constructor <;> linarith
      have mem : x ∈ Cset v := by
        refine ⟨xI, fun i => ?_, fun i j ij => ?_⟩
        · by_cases ia : i = a
          · rw [ia, ea]
          · exact (above i ia).2
        · by_cases ia : i = a
          · rw [ia, ea]
            linarith [h.a a j (fun c => ij (ia.trans c)), xI.1 j]
          by_cases ja : j = a
          · rw [ja, ea]
            have := am i a (fun c => ij (c.trans ja.symm))
            linarith [xI.1 i]
          linarith [yP i j ij, (above i ia).1, (above j ja).1]
      exact viaTriple x (inC x mem) a (by rw [ea]) fun i ia => (above i ia).1
    · -- two positive excesses
      obtain ⟨p, p', pp, hp⟩ := card_eq_two.1 c2
      obtain ⟨a, b, ab, hab, uab⟩ : ∃ a b, a ≠ b ∧ P = {a, b} ∧ u b ≤ u a := by
        rcases le_total (u p') (u p) with c | c
        · exact ⟨p, p', pp, hp, c⟩
        · exact ⟨p', p, pp.symm, by rw [hp, pair_comm], c⟩
      have apos : 0 < u a := (memP a).1 (by rw [hab]; simp)
      have bpos : 0 < u b := (memP b).1 (by rw [hab]; simp)
      obtain ⟨c, d, ac, ad, bc, bd, cd⟩ := two_more h4 ab
      have le0 : ∀ i, i ≠ a → i ≠ b → u i ≤ 0 := fun i ia ib => not_lt.1 fun e => by
        have := (memP i).2 e
        rw [hab, mem_insert, mem_singleton] at this
        exact this.elim ia ib
      have uc := le0 c ac.symm bc.symm
      have ud := le0 d ad.symm bd.symm
      have total := sumu a b c d ab ac ad bc bd cd
      have neg : u c < 0 ∨ u d < 0 := by
        rcases mem4 h4 ab ac ad bc bd cd n0 with e | e | e | e <;> rw [e] at n0neg
        · linarith
        · linarith
        · exact Or.inl n0neg
        · exact Or.inr n0neg
      rcases uab.eq_or_lt with eq | lt
      · refine absurd (inP y ⟨yi, a, b, c, d, ab, ac, ad, bc, bd, cd, ?_, apos.le, ?_, ?_,
          yP c d cd⟩) hn
        · show u a = u b
          exact eq.symm
        · linarith [yu c]
        · linarith [yu d]
      have ebig : E v < u a + u b := by
        rcases neg with e | e <;> linarith
      by_cases both : u c < 0 ∧ u d < 0
      · refine raise a b c d ab ac ad bc bd cd both.1 both.2 ?_
        exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
      -- one of the two others has excess zero
      obtain ⟨c', d', ac', ad', bc', bd', cd', zc, nd⟩ : ∃ c' d', a ≠ c' ∧ a ≠ d' ∧ b ≠ c' ∧
          b ≠ d' ∧ c' ≠ d' ∧ u c' = 0 ∧ u d' < 0 := by
        rcases neg with e | e
        · have : u d = 0 := le_antisymm ud (not_lt.1 fun f => both ⟨e, f⟩)
          exact ⟨d, c, ad, ac, bd, bc, cd.symm, this, e⟩
        · have : u c = 0 := le_antisymm uc (not_lt.1 fun f => both ⟨f, e⟩)
          exact ⟨c, d, ac, ad, bc, bd, cd, this, e⟩
      have total' := sumu a b c' d' ab ac' ad' bc' bd' cd'
      set γ := (max (u b) (E v / 2) + (u a + u b) / 2) / 2 with hγ
      have room : max (u b) (E v / 2) < (u a + u b) / 2 := max_lt (by linarith) (by linarith)
      have m1 := le_max_left (u b) (E v / 2)
      have m2 := le_max_right (u b) (E v / 2)
      exact shift a b c' d' ab ac' ad' bc' bd' cd' γ (by rw [hγ]; linarith)
        (by rw [hγ]; linarith) (by rw [hγ]; linarith) (by rw [hγ]; linarith)
        (by rw [hγ, zc]; linarith) a rfl
    · -- three positive excesses
      obtain ⟨d, hd⟩ := card_eq_one.1 (show Pᶜ.card = 1 by rw [card_compl]; omega)
      have dP : d ∉ P := mem_compl.1 (hd ▸ mem_singleton_self d)
      have pos : ∀ i, i ≠ d → 0 < u i := fun i id => by
        refine (memP i).1 (by_contra fun c => ?_)
        have : i ∈ Pᶜ := mem_compl.2 c
        rw [hd, mem_singleton] at this
        exact id this
      have nd : u d < 0 := by
        by_cases c : n0 = d
        · rw [← c]; exact n0neg
        · linarith [pos n0 c]
      -- order the three positive excesses
      obtain ⟨a, b, c, da, ab, ac, ad, bc, bd, cd, o1, o2⟩ : ∃ a b c : N, d = d ∧ a ≠ b ∧ a ≠ c ∧
          a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ u a ≤ u b ∧ u b ≤ u c := by
        obtain ⟨p, q', r, s, h1, h2, h3, h5, h6, h7, l1, l2, l3⟩ := sorted h4 u
        have pd : p = d := by
          by_contra e
          have := pos p e
          rcases mem4 h4 h1 h2 h3 h5 h6 h7 d with f | f | f | f <;> rw [f] at nd <;> linarith
        rw [pd] at h1 h2 h3
        exact ⟨q', r, s, rfl, h5, h6, h1.symm, h7, h2.symm, h3.symm, l2, l3⟩
      have total := sumu a b c d ab ac ad bc bd cd
      have apos := pos a ad
      set M := max (u b) (E v / 2) with hM
      have room : M < (u a + u b + u c) / 2 := max_lt (by linarith) (by linarith)
      set γ := (M + (u a + u b + u c) / 2) / 2 with hγ
      have m1 : u b ≤ M := le_max_left _ _
      have m2 : E v / 2 ≤ M := le_max_right _ _
      have γb : u b < γ := by rw [hγ]; linarith
      have γ0 : 0 < γ := by linarith [pos b bd]
      have γe : E v / 2 < γ := by rw [hγ]; linarith
      have γd : 2 * γ < E v - u d := by rw [hγ]; linarith
      -- the excess pair `a, b`, player `c` at its `m`
      obtain ⟨x, xI, ec, ea, eb, ed⟩ := mk4 c a b d ac.symm bc.symm cd ab ad bd
        (m v c) (m v a + γ) (m v b + γ) (m v d + (E v - 2 * γ))
        (m0 c) (by linarith [m0 a]) (by linarith [m0 b]) (by linarith [ynn d])
        (by
          have := msum c a b d ac.symm bc.symm cd ab ad bd
          linarith)
      have mem : x ∈ Pset v := by
        refine ⟨xI, a, b, c, d, ab, ac, ad, bc, bd, cd, by rw [ea, eb]; ring,
          by rw [ea]; linarith, by rw [ec], by rw [ed]; linarith, ?_⟩
        rw [ec, ed]
        linarith [h.a c d cd, ynn d]
      refine viaTriple x (inP x mem) c (by rw [ec]) fun i ic => ?_
      rcases mem4 h4 ac.symm bc.symm cd ab ad bd i with e | e | e | e
      · exact absurd e ic
      · rw [e, ea, yu a]; linarith
      · rw [e, eb, yu b]; linarith
      · rw [e, ed, yu d]; linarith

/-- When no segment and no piece with positive excess exists, the set is the core. -/
theorem core_stable (h4 : Fintype.card N = 4) (h : Hyp v) (empty : v ∅ = 0)
    (he : ∑ i, m v i ≥ v univ) (hf : ∀ k, f v k ≤ 0)
    (hp : ∀ i j k l : N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v univ ≤ m v i + m v j + v {k, l}) : IsStable v (core v) := by
  have σex : ∀ k : N, ∃ t, t ≠ k := fun k => by
    obtain ⟨b, -, -, kb, -⟩ := three_more h4 k
    exact ⟨b, kb.symm⟩
  choose σ hσ using σex
  have D := theoremD h4 h σ hσ
  have m0 : ∀ i : N, 0 ≤ m v i := fun i => by
    obtain ⟨b, -, -, ib, -⟩ := three_more h4 i
    exact le_trans (h.nonneg i b ib) (h.a i b ib)
  -- core = C
  have core_eq : core v = Cset v := by
    ext x
    constructor
    · rintro ⟨⟨s, x0⟩, hc⟩
      refine ⟨⟨fun i => h.single i ▸ x0 i, s⟩, fun i => ?_, fun i j ij => ?_⟩
      · have h1 := hc (univ.erase i)
        have h2 := sum_erase_add univ x (mem_univ i)
        unfold m; linarith
      · have := hc {i, j}
        rwa [sum_pair ij] at this
    · rintro ⟨⟨x0, s⟩, xm, xp⟩
      refine ⟨⟨s, fun i => by rw [h.single]; exact x0 i⟩, fun S => ?_⟩
      have S4 : S.card ≤ 4 := h4 ▸ card_le_univ S
      rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega)
        with c | c | c | c | c
      · rw [card_eq_zero.1 c, empty, sum_empty]
      · obtain ⟨i, rfl⟩ := card_eq_one.1 c
        rw [h.single, sum_singleton]; exact x0 i
      · obtain ⟨i, j, ij, rfl⟩ := card_eq_two.1 c
        rw [sum_pair ij]; exact xp i j ij
      · obtain ⟨r, hr⟩ := card_eq_one.1 (show Sᶜ.card = 1 by rw [card_compl]; omega)
        have Sr : S = univ.erase r := by rw [← compl_singleton, ← hr, compl_compl]
        have h2 := sum_erase_add univ x (mem_univ r)
        have h3 := xm r
        unfold m at h3
        rw [Sr]; linarith
      · rw [eq_univ_of_card S (by omega), s]
  have W_eq : W v σ = Cset v := by
    refine Set.Subset.antisymm ?_ fun x hx => Or.inl (Or.inl (Or.inl hx))
    rintro x (((hx | hx) | hx) | ⟨k, s, fp, -, -, -⟩)
    · exact hx
    · obtain ⟨xI, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, xk, xl, pkl⟩ := hx
      have s1 := xI.2
      rw [sum4 h4 ij ik il jk jl kl] at s1
      have := hp i j k l ij ik il jk jl kl
      have xi : x i ≤ m v i := by linarith
      have xj : x j ≤ m v j := by linarith
      have all : ∀ a, x a ≤ m v a := fun a => by
        rcases mem4 h4 ij ik il jk jl kl a with e | e | e | e <;> rw [e] <;> assumption
      refine ⟨xI, all, fun a b ab => ?_⟩
      -- the triple inequalities and the pair inequality of the piece
      have mm : x i = m v i ∨ 0 < x i - m v i := by
        rcases ex.eq_or_lt with c | c
        · exact Or.inl (by linarith)
        · exact Or.inr c
      rcases mm with c | c
      swap
      · linarith
      have cj : x j = m v j := by linarith
      have big : ∀ a : N, a = i ∨ a = j → ∀ b, a ≠ b → v {a, b} ≤ x a + x b := by
        intro a ha b ab
        have : m v a ≤ x a := by rcases ha with e | e <;> rw [e] <;> linarith
        linarith [h.a a b ab, xI.1 b]
      by_cases c1 : a = i ∨ a = j
      · exact big a c1 b ab
      by_cases c2 : b = i ∨ b = j
      · have := big b c2 a ab.symm
        rw [pair_comm]; linarith
      have mem : ∀ z : N, ¬ (z = i ∨ z = j) → z = k ∨ z = l := fun z hz => by
        rcases mem4 h4 ij ik il jk jl kl z with e | e | e | e
        · exact absurd (Or.inl e) hz
        · exact absurd (Or.inr e) hz
        · exact Or.inl e
        · exact Or.inr e
      rcases mem a c1 with e1 | e1 <;> rcases mem b c2 with e2 | e2 <;> rw [e1, e2] at ab ⊢
      · exact absurd rfl ab
      · exact pkl
      · rw [pair_comm]; linarith
      · exact absurd rfl ab
    · obtain ⟨⟨x0, s⟩, xm, -⟩ := hx
      have le : ∑ i, x i ≤ ∑ i, m v i := by rw [s]; exact he
      have each := (sum_eq_sum_iff_of_le fun i _ => xm i).1
        (le_antisymm (sum_le_sum fun i _ => xm i) le)
      refine ⟨⟨x0, s⟩, fun i => (each i (mem_univ i)).ge, fun a b ab => ?_⟩
      have := xm a
      linarith [h.a a b ab, x0 b]
    · exact absurd (hf k) (not_le.2 fp)
  rw [core_eq, ← W_eq]; exact D

end VNM.FourD

#print axioms VNM.FourD.theoremD
#print axioms VNM.FourD.core_stable
