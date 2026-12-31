import TheoremD

/-!
Theorem L (refereed hand proof): four players, core plus one segment.  Centre `c`, a leaf `s`.
Zero singletons, nonnegative pairs and pair ≤ triple are used instead of superadditivity; that
disjoint pairs are worth at most `v N` together follows from hypothesis (3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

open Finset

namespace VNM.TheoremL

open VNM.FourD

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (c s : N)

/-- The hypotheses. -/
structure Hyp : Prop where
  single : ∀ i, v {i} = 0
  nonneg : ∀ i j, i ≠ j → 0 ≤ v {i, j}
  mono : ∀ i j r, i ≠ j → r ≠ i → r ≠ j → v {i, j} ≤ v (univ.erase r)
  cs : c ≠ s
  f0 : 0 ≤ f v c
  h1 : ∀ j, j ≠ c → f v c ≤ v {c, j}
  h2 : ∀ j, j ≠ c → v {c, j} ≤ m v c
  h3 : ∀ j k, j ≠ c → k ≠ c → j ≠ k → v {j, k} ≤ m v j
  h4s : v {c, s} ≤ m v s
  h4 : ∀ j, j ≠ c → j ≠ s → v {c, j} - m v j ≤ f v c
  h5 : ∀ j, j ≠ c → f v j ≤ 0
  h6 : ∀ a b g h : N, a ≠ b → a ≠ g → a ≠ h → b ≠ g → b ≠ h → g ≠ h →
    v univ - v {a, b} ≤ m v g + m v h

/-- The segment. -/
def Lset : Set (N → ℝ) :=
  {x | ∃ t, 0 ≤ t ∧ t ≤ f v c ∧ x c = f v c - t ∧ x s = v {c, s} - f v c + t ∧
    ∀ j, j ≠ c → j ≠ s → x j = v {c, j} - f v c}

variable {v c s}

/-- The two further leaves, and the sum formula. -/
lemma labels (h4 : Fintype.card N = 4) (cs : c ≠ s) : ∃ j k, c ≠ j ∧ c ≠ k ∧ s ≠ j ∧ s ≠ k ∧
    j ≠ k := two_more h4 cs

lemma f_eq (h4 : Fintype.card N = 4) {i j k l : N} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    2 * f v i = v {i, j} + v {i, k} + v {i, l} - v univ := by
  have s := sum4 h4 ij ik il jk jl kl (fun t => v {t, i})
  have e := sum_erase_add univ (fun t => v {t, i}) (mem_univ i)
  unfold f
  have p : ∀ t : N, v {t, i} = v {i, t} := fun t => by rw [pair_comm]
  rw [p j, p k, p l] at s
  have : ∑ t ∈ univ.erase i, v {t, i} = v {i, j} + v {i, k} + v {i, l} := by linarith
  rw [this]; ring

lemma erase3 (h4 : Fintype.card N = 4) {r i j k : N} (ri : r ≠ i) (rj : r ≠ j) (rk : r ≠ k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : univ.erase r = {i, j, k} := by
  rw [four h4 ri rj rk ij ik jk, erase_insert (by simp [ri, rj, rk])]

lemma sum3 {i j k : N} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (g : N → ℝ) :
    ∑ t ∈ ({i, j, k} : Finset N), g t = g i + g j + g k := by
  rw [sum_insert (by simp [ij, ik]), sum_pair jk, add_assoc]

namespace Hyp

variable (H : Hyp v c s) (h4 : Fintype.card N = 4)
include H h4

lemma m0 (i : N) : 0 ≤ m v i := by
  by_cases ic : i = c
  · rw [ic]
    exact (H.nonneg c s H.cs).trans (H.h2 s H.cs.symm)
  · obtain ⟨k, l, ik, il, ck, cl, kl⟩ := two_more h4 ic
    exact (H.nonneg i k ik).trans (H.h3 i k ic ck.symm ik)

lemma pair_q (a b : N) (ab : a ≠ b) : v {a, b} ≤ v univ := by
  obtain ⟨g, k, ag, ak, bg, bk, gk⟩ := two_more h4 ab
  have h1 := H.mono a b g ab ag.symm bg.symm
  have h2 := H.m0 h4 g
  unfold m at h2
  linarith

/-- A pair of leaves and the complementary pair. -/
lemma disj_leaf {j k l : N} (cj : c ≠ j) (ck : c ≠ k) (cl : c ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (kl : k ≠ l) : v {c, j} + v {k, l} ≤ v univ := by
  have h1 := H.h3 k l ck.symm cl.symm kl
  have h2 := H.mono c j k cj ck.symm jk.symm
  unfold m at h1
  linarith

lemma disj {a b g k : N} (ab : a ≠ b) (ag : a ≠ g) (ak : a ≠ k) (bg : b ≠ g) (bk : b ≠ k)
    (gk : g ≠ k) : v {a, b} + v {g, k} ≤ v univ := by
  rcases mem4 h4 ab ag ak bg bk gk c with e | e | e | e
  · rw [← e] at ab ag ak ⊢
    exact H.disj_leaf h4 ab ag ak bg bk gk
  · rw [← e] at ab bg bk ⊢
    have := H.disj_leaf h4 ab.symm bg bk ag ak gk
    rwa [pair_comm c a] at this
  · rw [← e] at ag bg gk ⊢
    have := H.disj_leaf h4 gk ag.symm bg.symm ak.symm bk.symm ab
    linarith
  · rw [← e] at ak bk gk ⊢
    have := H.disj_leaf h4 gk.symm ak.symm bk.symm ag.symm bg.symm ab
    rw [pair_comm c g] at this
    linarith

/-- The centre of a point satisfying the pairs is at least `f`. -/
lemma centre {y : N → ℝ} (tot : ∑ i, y i = v univ) (p : Pairs v y) : f v c ≤ y c := by
  obtain ⟨j, k, cj, ck, sj, sk, jk⟩ := labels h4 H.cs
  have cs := H.cs
  have h1 := p c s cs
  have h2 := p c j cj
  have h3 := p c k ck
  have e := f_eq (v := v) h4 cs cj ck sj sk jk
  rw [sum4 h4 cs cj ck sj sk jk] at tot
  linarith

/-- The points of the segment. -/
lemma point {t : ℝ} (t0 : 0 ≤ t) (tf : t ≤ f v c) :
    ∃ x ∈ Lset v c s, Imp v x ∧ (∀ i, x i ≤ m v i) ∧ x c = f v c - t ∧
      x s = v {c, s} - f v c + t ∧ ∀ j, j ≠ c → j ≠ s → x j = v {c, j} - f v c := by
  obtain ⟨j, k, cj, ck, sj, sk, jk⟩ := labels h4 H.cs
  have cs := H.cs
  obtain ⟨x, xc, xs, xo⟩ : ∃ x : N → ℝ, x c = f v c - t ∧ x s = v {c, s} - f v c + t ∧
      ∀ i, i ≠ c → i ≠ s → x i = v {c, i} - f v c := by
    refine ⟨fun i => if i = c then f v c - t else if i = s then v {c, s} - f v c + t
      else v {c, i} - f v c, by simp, by simp [cs.symm], fun i ic is => by simp [ic, is]⟩
  have xj := xo j cj.symm sj.symm
  have xk := xo k ck.symm sk.symm
  have e := f_eq (v := v) h4 cs cj ck sj sk jk
  have f1s := H.h1 s cs.symm
  have f1j := H.h1 j cj.symm
  have f1k := H.h1 k ck.symm
  refine ⟨x, ⟨t, t0, tf, xc, xs, xo⟩, ⟨fun i => ?_, ?_⟩, fun i => ?_, xc, xs, xo⟩
  · rcases mem4 h4 cs cj ck sj sk jk i with h | h | h | h <;> rw [h] <;> linarith
  · rw [sum4 h4 cs cj ck sj sk jk, xc, xs, xj, xk]; linarith
  · rcases mem4 h4 cs cj ck sj sk jk i with h | h | h | h <;> rw [h]
    · have := H.h2 s cs.symm; linarith
    · have := H.h4s; linarith
    · have := H.h4 j cj.symm sj.symm; linarith
    · have := H.h4 k ck.symm sk.symm; linarith

lemma lset_imp {x : N → ℝ} (hx : x ∈ Lset v c s) : Imp v x ∧ ∀ i, x i ≤ m v i := by
  obtain ⟨t, t0, tf, xc, xs, xo⟩ := hx
  obtain ⟨y, -, imp, le, yc, ys, yo⟩ := H.point h4 t0 tf
  have : x = y := by
    funext i
    by_cases ic : i = c
    · rw [ic, xc, yc]
    by_cases is : i = s
    · rw [is, xs, ys]
    rw [xo i ic is, yo i ic is]
  exact this ▸ ⟨imp, le⟩

/-- A point of the set does not dominate another one through a pair. -/
lemma no_pair {x y : N → ℝ} (hx : x ∈ Cset v ∪ Lset v c s) (hy : y ∈ Cset v ∪ Lset v c s)
    {a b : N} (ab : a ≠ b) (le : x a + x b ≤ v {a, b}) (ha : y a < x a) (hb : y b < x b) :
    False := by
  obtain ⟨j, k, cj, ck, sj, sk, jk⟩ := labels h4 H.cs
  have cs := H.cs
  rcases hy with hy | hy
  · have := hy.2.2 a b ab
    linarith
  obtain ⟨t', t0', tf', yc, ys, yo⟩ := hy
  rcases hx with hx | hx
  · have cx := H.centre h4 hx.1.2 hx.2.2
    have key : ∀ l, l ≠ c → l ≠ s → y c < x c → y l < x l → x c + x l ≤ v {c, l} → False := by
      intro l lc ls _ h2 h3
      rw [yo l lc ls] at h2
      linarith
    have pab := hx.2.2 a b ab
    have yy : y a + y b < v {a, b} := by linarith
    obtain ⟨z, -, zimp, -, zc, zs, zo⟩ := H.point h4 t0' tf'
    have yz : y = z := by
      funext i
      by_cases ic : i = c
      · rw [ic, yc, zc]
      by_cases is : i = s
      · rw [is, ys, zs]
      rw [yo i ic is, zo i ic is]
    have e := f_eq (v := v) h4 cs cj ck sj sk jk
    -- the pairs of a segment point through `c, s` or among the leaves are satisfied
    have good : ∀ p r : N, p ≠ r → v {p, r} ≤ y p + y r ∨
        (p = c ∧ r ≠ c ∧ r ≠ s) ∨ (r = c ∧ p ≠ c ∧ p ≠ s) := by
      intro p r pr
      have yj := yo j cj.symm sj.symm
      have yk := yo k ck.symm sk.symm
      have d1 := H.disj h4 cj cs ck sj.symm jk sk
      have d2 := H.disj h4 ck cs cj sk.symm jk.symm sj
      have d3 := H.disj h4 cs cj ck sj sk jk
      have sw : ∀ p r : N, v {p, r} = v {r, p} := fun p r => by rw [pair_comm]
      rcases mem4 h4 cs cj ck sj sk jk p with h | h | h | h <;>
        rcases mem4 h4 cs cj ck sj sk jk r with h' | h' | h' | h' <;> subst h h' <;>
        first
          | exact absurd rfl pr
          | exact Or.inr (Or.inl ⟨rfl, cj.symm, sj.symm⟩)
          | exact Or.inr (Or.inl ⟨rfl, ck.symm, sk.symm⟩)
          | exact Or.inr (Or.inr ⟨rfl, cj.symm, sj.symm⟩)
          | exact Or.inr (Or.inr ⟨rfl, ck.symm, sk.symm⟩)
          | (left; rw [yc, ys]; linarith)
          | (left; rw [sw, yc, ys]; linarith)
          | (left; rw [ys, yj]; linarith)
          | (left; rw [sw, ys, yj]; linarith)
          | (left; rw [ys, yk]; linarith)
          | (left; rw [sw, ys, yk]; linarith)
          | (left; rw [yj, yk]; linarith)
          | (left; rw [sw, yj, yk]; linarith)
    rcases good a b ab with g | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · linarith
    · subst g1
      exact key b g2 g3 ha hb le
    · subst g1
      refine key a g2 g3 hb ha ?_
      rw [add_comm, pair_comm]; exact le
  · obtain ⟨t, t0, tf, xc, xs, xo⟩ := hx
    have same : ∀ l, l ≠ c → l ≠ s → ¬ y l < x l := fun l lc ls h => by
      rw [xo l lc ls, yo l lc ls] at h
      exact lt_irrefl _ h
    have cs' : ∀ p, y p < x p → p = c ∨ p = s := fun p hp => by
      by_contra h
      rw [not_or] at h
      exact same p h.1 h.2 hp
    have both : y c < x c → y s < x s → False := fun h1 h2 => by
      rw [xc, yc] at h1
      rw [xs, ys] at h2
      linarith
    rcases cs' a ha with h | h <;> rcases cs' b hb with h' | h'
    · exact ab (h.trans h'.symm)
    · exact both (h ▸ ha) (h' ▸ hb)
    · exact both (h' ▸ hb) (h ▸ ha)
    · exact ab (h.trans h'.symm)

end Hyp

/-- **Theorem L.** -/
theorem theoremL (h4 : Fintype.card N = 4) (H : Hyp v c s) :
    IsStable v (Cset v ∪ Lset v c s) := by
  obtain ⟨j0, k0, cj0, ck0, sj0, sk0, jk0⟩ := labels h4 H.cs
  have cs := H.cs
  have imps : ∀ x : N → ℝ, x ∈ imputations v ↔ Imp v x := fun x => by
    unfold imputations Imp
    simp only [Set.mem_setOf_eq, H.single]
    exact and_comm
  have inK : ∀ x ∈ Cset v ∪ Lset v c s, Imp v x ∧ ∀ i, x i ≤ m v i := by
    rintro x (hx | hx)
    exacts [⟨hx.1, hx.2.1⟩, H.lset_imp h4 hx]
  refine ⟨fun x hx => (imps x).2 (inK x hx).1, fun y hy => ?_⟩
  rw [imps] at hy
  constructor
  · rintro yK ⟨x, xK, S, ne, le, lt⟩
    have xi := inK x xK
    have yi := inK y yK
    have k4 : S.card ≤ 4 := h4 ▸ card_le_univ S
    have k1 : 0 < S.card := card_pos.2 ne
    have cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases cases with k | k | k | k
    · obtain ⟨i, rfl⟩ := card_eq_one.1 k
      rw [sum_singleton, H.single] at le
      have := lt i (mem_singleton_self _)
      linarith [yi.1.1 i]
    · obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 k
      rw [sum_pair ab] at le
      exact H.no_pair h4 xK yK ab le (lt a (by simp)) (lt b (by simp))
    · obtain ⟨r, hr⟩ : ∃ r, Sᶜ = {r} := card_eq_one.1 (by rw [card_compl, h4, k])
      have e : S = univ.erase r := by
        rw [← compl_compl S, hr, compl_eq_univ_sdiff, sdiff_singleton_eq_erase]
      have sx := sum_erase_add univ x (mem_univ r)
      have sy := sum_erase_add univ y (mem_univ r)
      rw [xi.1.2] at sx
      rw [hy.2] at sy
      rw [← e] at sx sy
      have lt' := sum_lt_sum_of_nonempty ne lt
      have mr : v S = v univ - m v r := by unfold m; rw [e]; ring
      have := yi.2 r
      linarith
    · have e : S = univ := eq_univ_of_card _ (by rw [k, h4])
      have lt' := sum_lt_sum_of_nonempty ne lt
      rw [e, xi.1.2, hy.2] at lt'
      exact lt_irrefl _ lt'
  · intro no
    by_contra yK
    apply no
    have dom2 : ∀ x ∈ Cset v ∪ Lset v c s, ∀ a b : N, a ≠ b → x a + x b ≤ v {a, b} →
        y a < x a → y b < x b → ∃ x ∈ Cset v ∪ Lset v c s, Dominates v x y := by
      intro x xK a b ab le ha hb
      refine ⟨x, xK, {a, b}, insert_nonempty _ _, by rw [sum_pair ab]; exact le, fun i hi => ?_⟩
      rcases mem_insert.1 hi with h | h
      · rw [h]; exact ha
      · rw [mem_singleton.1 h]; exact hb
    by_cases low : y c < f v c
    · -- A
      set d := f v c - y c with hd
      have yj := sum4 h4 cs cj0 ck0 sj0 sk0 jk0 y
      rw [hy.2] at yj
      have e := f_eq (v := v) h4 cs cj0 ck0 sj0 sk0 jk0
      by_cases neg : ∃ l, l ≠ c ∧ y l < v {c, l} - f v c
      · obtain ⟨l, lc, hl⟩ := neg
        obtain ⟨x, xK, -, -, xc, xs, xo⟩ := H.point h4 le_rfl H.f0
        have xl : x l = v {c, l} - f v c := by
          by_cases ls : l = s
          · rw [ls, xs, add_zero]
          · exact xo l lc ls
        rw [sub_zero] at xc
        refine dom2 x (Or.inr xK) c l lc.symm (by rw [xc, xl]; linarith) (by rw [xc]; exact low)
          (by rw [xl]; exact hl)
      · have ge : ∀ l, l ≠ c → v {c, l} - f v c ≤ y l := fun l lc =>
          not_lt.1 fun h => neg ⟨l, lc, h⟩
        have g1 := ge j0 cj0.symm
        have g2 := ge k0 ck0.symm
        have g3 := ge s cs.symm
        set es := y s - (v {c, s} - f v c) with hes
        by_cases eq : y j0 = v {c, j0} - f v c ∧ y k0 = v {c, k0} - f v c
        · exfalso
          apply yK
          refine Or.inr ⟨d, by linarith, by linarith [hy.1 c], by linarith,
            by linarith [eq.1, eq.2], fun l lc ls => ?_⟩
          rcases mem4 h4 cs cj0 ck0 sj0 sk0 jk0 l with h | h | h | h
          exacts [absurd h lc, absurd h ls, h ▸ eq.1, h ▸ eq.2]
        · have lt : es < d := by
            rw [not_and_or] at eq
            rcases eq with h | h
            · have := lt_of_le_of_ne g1 (Ne.symm h)
              linarith
            · have := lt_of_le_of_ne g2 (Ne.symm h)
              linarith
          obtain ⟨t, t1, t2⟩ := exists_between lt
          have es0 : 0 ≤ es := by linarith
          obtain ⟨x, xK, -, -, xc, xs, -⟩ := H.point h4 (t := t) (by linarith)
            (by linarith [hy.1 c])
          exact dom2 x (Or.inr xK) c s cs (by rw [xc, xs]; linarith) (by rw [xc]; linarith)
            (by rw [xs]; linarith)
    rw [not_lt] at low
    by_cases P : Pairs v y
    · -- C
      have big : ∃ r, m v r < y r := by
        by_contra h
        exact yK (Or.inl ⟨hy, fun i => not_lt.1 fun k => h ⟨i, k⟩, P⟩)
      obtain ⟨r, hr⟩ := big
      have small : ∀ i, i ≠ r → y i < m v i := fun i ir => by
        obtain ⟨g, k, ig, ik, rg, rk, gk⟩ := two_more h4 ir
        have h1 := P g k gk
        have h2 := H.h6 g k i r gk ig.symm rg.symm ik.symm rk.symm ir
        have h3 := sum4 h4 ir ig ik rg rk gk y
        rw [hy.2] at h3
        linarith
      obtain ⟨i0, i0r, hi0⟩ : ∃ i, i ≠ r ∧ v univ - m v r ≤ ∑ t ∈ univ.erase r, m v t := by
        obtain ⟨i, ir, ic⟩ : ∃ i, i ≠ r ∧ (r = c ∨ i ≠ c) := by
          by_cases rc : r = c
          · exact ⟨s, fun h => cs (rc.symm.trans h.symm), Or.inl rc⟩
          · by_cases rs : r = s
            · exact ⟨j0, fun h => sj0 (rs.symm.trans h.symm), Or.inr cj0.symm⟩
            · exact ⟨s, Ne.symm rs, Or.inr cs.symm⟩
        obtain ⟨g, k, ig, ik, rg, rk, gk⟩ := two_more h4 ir
        refine ⟨i, ir, ?_⟩
        have h1 := H.h6 i r g k ir ig ik rg rk gk
        have h2 : v {i, r} ≤ m v r := by
          by_cases rc : r = c
          · rw [rc, pair_comm]
            exact H.h2 i (fun h => ir (h.trans rc.symm))
          · have ic' : i ≠ c := ic.resolve_left rc
            rw [pair_comm]
            exact H.h3 r i rc ic' ir.symm
        have h3 := H.m0 h4 i
        rw [erase3 h4 ir.symm rg rk ig ik gk, sum3 ig ik gk]
        linarith
      have sy := sum_erase_add univ y (mem_univ r)
      rw [hy.2] at sy
      have ne : (univ.erase r).Nonempty := ⟨i0, mem_erase.2 ⟨i0r, mem_univ _⟩⟩
      set D := ∑ t ∈ univ.erase r, (m v t - y t) with hD
      have Dv : D = ∑ t ∈ univ.erase r, m v t - ∑ t ∈ univ.erase r, y t := by
        rw [hD, sum_sub_distrib]
      have Dge : y r - m v r ≤ D := by linarith
      have D0 : 0 < D := by linarith
      set δ := (y r - m v r) / D with hδ
      have δ0 : 0 < δ := div_pos (by linarith) D0
      have δ1 : δ ≤ 1 := (div_le_one D0).2 Dge
      have δD : δ * D = y r - m v r := div_mul_cancel₀ _ D0.ne'
      obtain ⟨x, xr, xo⟩ : ∃ x : N → ℝ, x r = m v r ∧
          ∀ i, i ≠ r → x i = y i + δ * (m v i - y i) := by
        exact ⟨fun i => if i = r then m v r else y i + δ * (m v i - y i), by simp,
          fun i ir => by simp [ir]⟩
      have up : ∀ i, i ≠ r → y i < x i := fun i ir => by
        rw [xo i ir]
        have := mul_pos δ0 (sub_pos.2 (small i ir))
        linarith
      have le : ∀ i, x i ≤ m v i := fun i => by
        by_cases ir : i = r
        · rw [ir, xr]
        rw [xo i ir]
        have := mul_le_mul_of_nonneg_right δ1 (sub_nonneg.2 (small i ir).le)
        linarith
      have sumr : ∑ t ∈ univ.erase r, x t = v univ - m v r := by
        have : ∑ t ∈ univ.erase r, x t = ∑ t ∈ univ.erase r, (y t + δ * (m v t - y t)) :=
          sum_congr rfl fun t ht => xo t (mem_erase.1 ht).1
        rw [this, sum_add_distrib, ← mul_sum, ← hD, δD]
        linarith
      have x0 : ∀ i, 0 ≤ x i := fun i => by
        by_cases ir : i = r
        · rw [ir, xr]; exact H.m0 h4 r
        exact (hy.1 i).trans (up i ir).le
      have tot : ∑ i, x i = v univ := by
        rw [← sum_erase_add univ x (mem_univ r), sumr, xr]; ring
      -- the pairs through `r`
      have thr : ∀ i, i ≠ r → v {i, r} ≤ x i + x r := fun i ir => by
        have h1 := up i ir
        have h2 := hy.1 i
        rw [xr]
        by_cases rc : r = c
        · have := H.h2 i (fun h => ir (h.trans rc.symm))
          rw [rc, pair_comm]
          linarith
        by_cases ic : i = c
        · rw [ic]
          by_cases rs : r = s
          · have := H.h4s
            rw [rs]
            have := hy.1 c
            rw [ic] at h1
            linarith
          · have := H.h4 r rc rs
            rw [ic] at h1
            linarith
        · have := H.h3 r i rc ic ir.symm
          rw [pair_comm]
          linarith
      have pairs : Pairs v x := fun a b ab => by
        by_cases ar : a = r
        · rw [ar, pair_comm, add_comm]
          exact thr b (fun h => ab (ar.trans h.symm))
        by_cases br : b = r
        · rw [br]; exact thr a ar
        linarith [P a b ab, up a ar, up b br]
      refine ⟨x, Or.inl ⟨⟨x0, tot⟩, le, pairs⟩, univ.erase r, ne, ?_,
        fun i hi => up i (mem_erase.1 hi).1⟩
      rw [sumr]; unfold m; linarith
    · -- B
      obtain ⟨a, b, ab, viol⟩ : ∃ a b : N, a ≠ b ∧ y a + y b < v {a, b} := by
        unfold Pairs at P
        push Not at P
        exact P
      obtain ⟨g, k, ag, ak, bg, bk, gk⟩ := two_more h4 ab
      set δ := v {a, b} - y a - y b with hδ
      obtain ⟨xa, hxa⟩ : ∃ r, r = y a + δ / 2 := ⟨_, rfl⟩
      obtain ⟨xb, hxb⟩ : ∃ r, r = y b + δ / 2 := ⟨_, rfl⟩
      have ab' : xa + xb = v {a, b} := by rw [hxa, hxb, hδ]; ring
      have ya : y a < xa := by linarith
      have yb : y b < xb := by linarith
      have xa0 : 0 ≤ xa := (hy.1 a).trans ya.le
      have xb0 : 0 ≤ xb := (hy.1 b).trans yb.le
      -- bounds for the two players of the violated pair
      have bnd : ∀ p r : N, p ≠ r → ∀ xp xr : ℝ, xp + xr = v {p, r} → y p < xp → y r < xr →
          0 ≤ xp → 0 ≤ xr → xp ≤ m v p ∧ f v p ≤ xp := by
        intro p r pr xp xr sm yp yr p0 r0
        by_cases pc : p = c
        · have rc : r ≠ c := fun h => pr (pc.trans h.symm)
          rw [pc] at yp sm ⊢
          exact ⟨by linarith [H.h2 r rc], by linarith⟩
        refine ⟨?_, (H.h5 p pc).trans p0⟩
        by_cases rc : r = c
        · rw [rc, pair_comm] at sm
          rw [rc] at yr
          by_cases ps : p = s
          · have := H.h4s
            rw [ps] at sm ⊢
            linarith
          · linarith [H.h4 p pc ps]
        · linarith [H.h3 p r pc rc pr]
      have bda := bnd a b ab xa xb ab' ya yb xa0 xb0
      have bdb := bnd b a ab.symm xb xa (by rw [add_comm, pair_comm]; exact ab') yb ya xb0 xa0
      -- what is left for each of the other two players
      have need : ∀ p : N, ∀ xp : ℝ, y p < xp → 0 ≤ xp → ∀ o : N, o ≠ p →
          v {p, o} - xp ≤ m v o := by
        intro p xp yp p0 o op
        by_cases oc : o = c
        · have pc : p ≠ c := fun h => op (oc.trans h.symm)
          have := H.h2 p pc
          rw [oc, pair_comm]
          linarith
        by_cases pc : p = c
        · rw [pc] at yp ⊢
          by_cases os : o = s
          · have := H.h4s
            rw [os]; linarith
          · linarith [H.h4 o oc os]
        · have := H.h3 o p oc pc op
          rw [pair_comm]
          linarith
      have pairle : ∀ p o t : N, p ≠ o → t ≠ p → t ≠ o → ∀ xt : ℝ, xt ≤ m v t →
          v {p, o} + xt ≤ v univ := fun p o t po tp tn xt h => by
        have := H.mono p o t po tp tn
        unfold m at h
        linarith
      have g1 := pairle a g b ag ab.symm bg xb bdb.1
      have g2 := pairle a k b ak ab.symm bk xb bdb.1
      have g3 := pairle b g a bg ab ag xa bda.1
      have g4 := pairle b k a bk ab ak xa bda.1
      have ea := f_eq (v := v) h4 ab ag ak bg bk gk
      have eb := f_eq (v := v) h4 ab.symm bg bk ag ak gk
      rw [show v {b, a} = v {a, b} by rw [pair_comm]] at eb
      have fa := bda.2
      have fb := bdb.2
      have d1 := H.disj h4 ag ab ak bg.symm gk bk
      have d2 := H.disj h4 ak ab ag bk.symm gk.symm bg
      have d3 := H.disj h4 ab ag ak bg bk gk
      have w0 := H.pair_q h4 a b ab
      set Lg := max 0 (max (v {a, g} - xa) (v {b, g} - xb)) with hLg
      set Lk := max 0 (max (v {a, k} - xa) (v {b, k} - xb)) with hLk
      have Lgm : Lg ≤ m v g := max_le (H.m0 h4 g) (max_le (need a xa ya xa0 g ag.symm)
        (need b xb yb xb0 g bg.symm))
      have Lkm : Lk ≤ m v k := max_le (H.m0 h4 k) (max_le (need a xa ya xa0 k ak.symm)
        (need b xb yb xb0 k bk.symm))
      have Ls : Lg + Lk ≤ v univ - v {a, b} := by
        have c1 : Lg = 0 ∨ Lg = v {a, g} - xa ∨ Lg = v {b, g} - xb := by
          rcases max_choice (0 : ℝ) (max (v {a, g} - xa) (v {b, g} - xb)) with h | h
          · exact Or.inl (hLg.trans h)
          rcases max_choice (v {a, g} - xa) (v {b, g} - xb) with h' | h'
          · exact Or.inr (Or.inl (hLg.trans (h.trans h')))
          · exact Or.inr (Or.inr (hLg.trans (h.trans h')))
        have c2 : Lk = 0 ∨ Lk = v {a, k} - xa ∨ Lk = v {b, k} - xb := by
          rcases max_choice (0 : ℝ) (max (v {a, k} - xa) (v {b, k} - xb)) with h | h
          · exact Or.inl (hLk.trans h)
          rcases max_choice (v {a, k} - xa) (v {b, k} - xb) with h' | h'
          · exact Or.inr (Or.inl (hLk.trans (h.trans h')))
          · exact Or.inr (Or.inr (hLk.trans (h.trans h')))
        rcases c1 with h | h | h <;> rcases c2 with h' | h' | h' <;> rw [h, h'] <;> linarith
      have up := H.h6 a b g k ab ag ak bg bk gk
      obtain ⟨xg, hxg⟩ : ∃ r, r = min (m v g) (v univ - v {a, b} - Lk) := ⟨_, rfl⟩
      obtain ⟨xk, hxk⟩ : ∃ r, r = v univ - v {a, b} - xg := ⟨_, rfl⟩
      have gl : Lg ≤ xg := by rw [hxg]; exact le_min Lgm (by linarith)
      have gu : xg ≤ m v g := hxg ▸ min_le_left _ _
      have kl : Lk ≤ xk := by
        have : xg ≤ v univ - v {a, b} - Lk := hxg ▸ min_le_right _ _
        linarith
      have ku : xk ≤ m v k := by
        rcases min_choice (m v g) (v univ - v {a, b} - Lk) with h | h <;> rw [h] at hxg <;> linarith
      have g0 : 0 ≤ xg := le_trans (le_max_left _ _) gl
      have k0 : 0 ≤ xk := le_trans (le_max_left _ _) kl
      have ag' : v {a, g} ≤ xa + xg := by
        have : v {a, g} - xa ≤ Lg := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have bg' : v {b, g} ≤ xb + xg := by
        have : v {b, g} - xb ≤ Lg := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have ak' : v {a, k} ≤ xa + xk := by
        have : v {a, k} - xa ≤ Lk := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have bk' : v {b, k} ≤ xb + xk := by
        have : v {b, k} - xb ≤ Lk := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      obtain ⟨x, va, vb, vg, vk⟩ : ∃ x : N → ℝ, x a = xa ∧ x b = xb ∧ x g = xg ∧ x k = xk :=
        ⟨fun i => if i = a then xa else if i = b then xb else if i = g then xg else xk,
          by simp, by simp [ab.symm], by simp [ag.symm, bg.symm],
          by simp [ak.symm, bk.symm, gk.symm]⟩
      have imp : Imp v x := by
        refine ⟨fun i => ?_, ?_⟩
        · rcases mem4 h4 ab ag ak bg bk gk i with h | h | h | h <;> rw [h]
          exacts [va ▸ xa0, vb ▸ xb0, vg ▸ g0, vk ▸ k0]
        · rw [sum4 h4 ab ag ak bg bk gk, va, vb, vg, vk, hxk]; linarith
      have le : ∀ i, x i ≤ m v i := fun i => by
        rcases mem4 h4 ab ag ak bg bk gk i with h | h | h | h <;> rw [h]
        exacts [va ▸ bda.1, vb ▸ bdb.1, vg ▸ gu, vk ▸ ku]
      have pairs : Pairs v x := by
        have sw : ∀ p r : N, v {p, r} ≤ x p + x r → v {r, p} ≤ x r + x p := fun p r h => by
          rw [pair_comm, add_comm]; exact h
        have p1 : v {a, b} ≤ x a + x b := by rw [va, vb, ab']
        have p2 : v {a, g} ≤ x a + x g := by rw [va, vg]; exact ag'
        have p3 : v {a, k} ≤ x a + x k := by rw [va, vk]; exact ak'
        have p4 : v {b, g} ≤ x b + x g := by rw [vb, vg]; exact bg'
        have p5 : v {b, k} ≤ x b + x k := by rw [vb, vk]; exact bk'
        have p6 : v {g, k} ≤ x g + x k := by rw [vg, vk, hxk]; linarith
        intro p r pr
        rcases mem4 h4 ab ag ak bg bk gk p with h | h | h | h <;>
          rcases mem4 h4 ab ag ak bg bk gk r with h' | h' | h' | h' <;> rw [h, h'] <;>
          first
            | exact absurd (h.trans h'.symm) pr
            | assumption
            | (apply sw; assumption)
      exact dom2 x (Or.inl ⟨imp, le, pairs⟩) a b ab (by rw [va, vb, ab']) (by rw [va]; exact ya)
        (by rw [vb]; exact yb)

theorem solvable (h4 : Fintype.card N = 4) (H : Hyp v c s) : Solvable v :=
  ⟨_, theoremL h4 H⟩

/-! ## The member: players `0..3`, centre `2`, leaf `1`, `v N = 1` (the worths of the hand example
divided by `8`) -/

def tw (S : Finset (Fin 4)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then
    (if S = {0, 2} then 5 else if S = {0, 3} then 1 else if S = {1, 2} then 2
      else if S = {2, 3} then 5 else 0)
  else if S.card = 3 then (if S = {0, 1, 3} then 3 else 5)
  else 8

noncomputable def member : Finset (Fin 4) → ℝ := fun S => (tw S : ℝ) / 8

lemma member_val (S : Finset (Fin 4)) (n : ℕ) (h : tw S = n) : member S = n / 8 := by
  unfold member; rw [h]

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 4), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

lemma member_superadditive : Superadditive member := fun S U d => by
  unfold member
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U d) (by norm_num)

lemma member_hyp : Hyp member 2 1 := by
  have m0 : m member 0 = 3 / 8 := by
    unfold m; rw [member_val univ 8 (by decide), member_val (univ.erase 0) 5 (by decide)]; norm_num
  have m1 : m member 1 = 3 / 8 := by
    unfold m; rw [member_val univ 8 (by decide), member_val (univ.erase 1) 5 (by decide)]; norm_num
  have m2 : m member 2 = 5 / 8 := by
    unfold m; rw [member_val univ 8 (by decide), member_val (univ.erase 2) 3 (by decide)]; norm_num
  have m3 : m member 3 = 3 / 8 := by
    unfold m; rw [member_val univ 8 (by decide), member_val (univ.erase 3) 5 (by decide)]; norm_num
  have p01 : member {0, 1} = 0 := by rw [member_val _ 0 (by decide)]; norm_num
  have p02 : member {0, 2} = 5 / 8 := by rw [member_val _ 5 (by decide)]; norm_num
  have p03 : member {0, 3} = 1 / 8 := by rw [member_val _ 1 (by decide)]; norm_num
  have p12 : member {1, 2} = 2 / 8 := by rw [member_val _ 2 (by decide)]; norm_num
  have p13 : member {1, 3} = 0 := by rw [member_val _ 0 (by decide)]; norm_num
  have p23 : member {2, 3} = 5 / 8 := by rw [member_val _ 5 (by decide)]; norm_num
  have p10 : member {1, 0} = 0 := by rw [pair_comm, p01]
  have p20 : member {2, 0} = 5 / 8 := by rw [pair_comm, p02]
  have p30 : member {3, 0} = 1 / 8 := by rw [pair_comm, p03]
  have p21 : member {2, 1} = 2 / 8 := by rw [pair_comm, p12]
  have p31 : member {3, 1} = 0 := by rw [pair_comm, p13]
  have p32 : member {3, 2} = 5 / 8 := by rw [pair_comm, p23]
  have one : member univ = 1 := by rw [member_val univ 8 (by decide)]; norm_num
  have h4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have f0 : f member 0 = -1 / 8 := by
    have := f_eq (v := member) h4 (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [p01, p02, p03, one] at this; linarith
  have f1 : f member 1 = -3 / 8 := by
    have := f_eq (v := member) h4 (i := 1) (j := 0) (k := 2) (l := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [p10, p12, p13, one] at this; linarith
  have f2 : f member 2 = 2 / 8 := by
    have := f_eq (v := member) h4 (i := 2) (j := 0) (k := 1) (l := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [p20, p21, p23, one] at this; linarith
  have f3 : f member 3 = -1 / 8 := by
    have := f_eq (v := member) h4 (i := 3) (j := 0) (k := 1) (l := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [p30, p31, p32, one] at this; linarith
  refine
    { single := fun i => by
        rw [member_val _ 0 (by unfold tw; rw [if_pos (by rw [card_singleton])])]; norm_num
      nonneg := fun _ _ _ => by unfold member; positivity
      mono := fun i j r _ ri rj => ?_
      cs := by decide
      f0 := by rw [f2]; norm_num
      h1 := fun j jc => ?_
      h2 := fun j jc => ?_
      h3 := fun j k jc kc jk => ?_
      h4s := by rw [p21, m1]; norm_num
      h4 := fun j jc js => ?_
      h5 := fun j jc => ?_
      h6 := fun a b g h ab ag ah bg bh gh => ?_ }
  · have sub : ({i, j} : Finset (Fin 4)) ⊆ univ.erase r := by
      intro t ht
      rcases mem_insert.1 ht with h | ht
      · rw [h]; exact mem_erase.2 ⟨ri.symm, mem_univ _⟩
      · rw [mem_singleton.1 ht]; exact mem_erase.2 ⟨rj.symm, mem_univ _⟩
    have := member_superadditive {i, j} (univ.erase r \ {i, j}) disjoint_sdiff
    rw [union_sdiff_of_subset sub] at this
    have z : 0 ≤ member (univ.erase r \ {i, j}) := by unfold member; positivity
    linarith
  · fin_cases j <;> first | exact absurd rfl jc | (simp only [Fin.reduceFinMk, f2, p20, p21, p23]; norm_num)
  · fin_cases j <;> first | exact absurd rfl jc | (simp only [Fin.reduceFinMk, m2, p20, p21, p23]; norm_num)
  · fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl jc
      | exact absurd rfl kc
      | exact absurd rfl jk
      | (simp only [Fin.reduceFinMk, p01, p03, p13, p10, p30, p31, m0, m1, m3]; norm_num)
  · fin_cases j <;> first
      | exact absurd rfl jc
      | exact absurd rfl js
      | (simp only [Fin.reduceFinMk, p20, p23, m0, m3, f2]; norm_num)
  · fin_cases j <;> first | exact absurd rfl jc | (simp only [Fin.reduceFinMk, f0, f1, f3]; norm_num)
  · rw [one]
    fin_cases a <;> fin_cases b <;> (try exact absurd rfl ab) <;> fin_cases g <;>
      (try exact absurd rfl ag) <;> (try exact absurd rfl bg) <;> fin_cases h <;>
      first
        | exact absurd rfl ah
        | exact absurd rfl bh
        | exact absurd rfl gh
        | (simp only [Fin.reduceFinMk, p01, p02, p03, p12, p13, p23, p10, p20, p30, p21, p31,
            p32, m0, m1, m2, m3]; norm_num)

/-- Condition (a) of Theorem D fails in the member: `v {2,3} > m 3`. -/
lemma member_not_D : ¬ VNM.FourD.Hyp member := fun h => by
  have := h.a 3 2 (by decide)
  rw [member_val _ 5 (by decide)] at this
  unfold m at this
  rw [member_val univ 8 (by decide), member_val (univ.erase 3) 5 (by decide)] at this
  norm_num at this

theorem member_solvable : Solvable member := solvable (Fintype.card_fin 4) member_hyp

end VNM.TheoremL

#print axioms VNM.TheoremL.theoremL
#print axioms VNM.TheoremL.solvable
#print axioms VNM.TheoremL.member_solvable
