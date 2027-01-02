import TypeH5
import OwnND5

/-!
# Types N and D without H1 ([20])

The shared `W` sheets do without H1 the states where a couple row fails (`Weak`), the sets `Zp`
serve the rest (`propsH`), and own-piece stability holds with the dominators taken from `Hi`
(`ownH`).  The proofs are those of `TypeW5` and `OwnND5` with the H1 steps removed.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace W3

/-- The couple entry of `c_h(j)` is met. -/
theorem thrC (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (t : ℝ) (j : Fin 5) (lt : Lev v h t)
    (ta : j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ t)
    (tb : j = b → lv v h + Ex v h {h, b, c} ≤ t)
    (tc : j = c → lv v h + EE v h a b c ≤ t)
    (jm : j = a ∨ j = b ∨ j = c ∨ j = d) : Cpl v h j t := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have L := lv_le h _ lt
  intro U U' cU mU cU' mU' cp
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  by_cases bU : 0 < Ex v h U
  swap
  · exact Or.inl (lev_of_good (not_lt.1 bU))
  by_cases bU' : 0 < Ex v h U'
  swap
  · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
  refine Or.inr (Or.inr ?_)
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  rw [S]
  have XE : ∀ W, X v h W = Ex v h W - lv v h := fun W => by unfold Ex; ring
  have symm : Couple h j U U' → Couple h j U' U := by
    rintro ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
    · exact ⟨ne.symm, Or.inl c'.symm⟩
    · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
    · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
  -- which partners can make each couple
  have share : ∀ x y z : Fin 5, h ≠ x → h ≠ y → h ≠ z → x ≠ y → x ≠ z → y ≠ z →
      Couple h j {h, x, y} {h, x, z} → j ≠ h → j ≠ y ∧ j ≠ z := by
    rintro x y z hx hy hz xy xz yz ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩ jh
    · have a1 : x ∈ ({h, x, y} : Finset (Fin 5)).erase h := by simp [Ne.symm hx]
      have a2 : x ∈ ({h, x, z} : Finset (Fin 5)).erase h := by simp [Ne.symm hx]
      exact absurd a2 (Finset.disjoint_left.1 c' a1)
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e] at m2; simp [Ne.symm hy, Ne.symm xy, yz] at m2
      · rw [e] at m1; simp [Ne.symm hz, Ne.symm xz, Ne.symm yz] at m1
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · exact m1 (by rw [e]; simp)
      · exact m2 (by rw [e]; simp)
  have jh : j ≠ h := by
    rcases jm with r | r | r | r <;> rw [r]
    exacts [Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd]
  have sw : ∀ x y : Fin 5, ({h, x, y} : Finset (Fin 5)) = {h, y, x} := fun x y => by
    rw [Finset.pair_comm]
  have e2 := T.le1
  have e3 := T.le2
  have dD := F.dD
  have C1 : Couple h j {h, a, b} {h, a, c} →
      X v h {h, a, b} + X v h {h, a, c} + 3 * fv v h ≤ t := by
    intro c1
    have q := share a b c ha hb hc ab ac bc c1 jh
    have : j = a ∨ j = d := by
      rcases jm with r | r | r | r
      exacts [Or.inl r, absurd r q.1, absurd r q.2, Or.inr r]
    have := ta this
    rw [XE, XE]; linarith
  have C2 : Couple h j {h, a, b} {h, b, c} →
      X v h {h, a, b} + X v h {h, b, c} + 3 * fv v h ≤ t := by
    intro c1
    rw [sw a b] at c1
    have q := share b a c hb ha hc (Ne.symm ab) bc ac c1 jh
    rcases jm with r | r | r | r
    · exact absurd r q.1
    · have := tb r; rw [XE, XE]; linarith
    · exact absurd r q.2
    · have := ta (Or.inr r); rw [XE, XE]; linarith
  have C3 : Couple h j {h, a, c} {h, b, c} →
      X v h {h, a, c} + X v h {h, b, c} + 3 * fv v h ≤ t := by
    intro c1
    rw [sw a c, sw b c] at c1
    have q := share c a b hc ha hb (Ne.symm ac) (Ne.symm bc) ab c1 jh
    have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    rcases jm with r | r | r | r
    · exact absurd r q.1
    · exact absurd r q.2
    · have := tc r; rw [XE, XE]; linarith
    · have := ta (Or.inr r); rw [XE, XE]; linarith
  rcases T.only U (mem U cU mU) bU with r | r | r <;>
    rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' <;> rw [r, r'] at cp symm ⊢
  · exact absurd rfl cp.1
  · exact C1 cp
  · exact C2 cp
  · rw [add_comm (X v h {h, a, c})]; exact C1 (symm cp)
  · exact absurd rfl cp.1
  · exact C3 cp
  · rw [add_comm (X v h {h, b, c})]; exact C2 (symm cp)
  · rw [add_comm (X v h {h, b, c})]; exact C3 (symm cp)
  · exact absurd rfl cp.1

set_option maxHeartbeats 2000000 in
/-- (L), (B1), (B2) of `W` with lower pieces, without H1. -/
theorem weak_W (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (Low : Set (Fin 5 → ℝ))
    (hL : ∀ z ∈ VNM.imputations v, z ∉ W v h a b c d ∪ Low → ¬ Lev v h (z h) →
      ∃ x ∈ (W v h a b c d ∪ Low) ∪ VNM.core v, VNM.Dominates v x z) :
    Weak v h (W v h a b c d ∪ Low) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨hp, pd, inj, -⟩ := partners n
  have e2 := T.le1
  have e3 := T.le2
  have e30 := T.bbc
  have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have dd : De v h a b = Ex v h {h, a, b} := rfl
  have x0 : ex v h a b c 0 = Ex v h {h, b, c} := rfl
  have x1 : ex v h a b c 1 = Ex v h {h, a, c} := rfl
  have x2 : ex v h a b c 2 = Ex v h {h, a, b} := rfl
  have P0 : P a b c 0 = a := rfl
  have P1 : P a b c 1 = b := rfl
  have P2' : P a b c 2 = c := rfl
  refine ⟨fun z hz zK _ nl => hL z hz zK nl, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz _ _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jm : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    -- a point of `W` with `rho = 0` at the partner of index `i`
    have use : ∀ (i j1 j2 : Fin 3), i ≠ j1 → i ≠ j2 → j1 ≠ j2 → j = P a b c i →
        ∀ cap : ℝ, z h - lv v h < cap → cap ≤ Ex v h {h, a, c} →
        (∀ k, z h - lv v h < k → k < cap →
          0 ≤ (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 ∧
          ex v h a b c i - De v h a b - 2 * k ≤ 0) →
        ∃ x ∈ (W v h a b c d ∪ Low) ∪ VNM.core v, VNM.Dominates v x z := by
      intro i j1 j2 i1 i2 i12 ji cap cl ce ok
      have zj' : z h + z (P a b c i) < v {h, P a b c i} := ji ▸ zj
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min cl (show z h - lv v h < v {h, P a b c i} - z (P a b c i) - lv v h by linarith))
      have a1 := k2.trans_le (min_le_left _ _)
      have a2 := k2.trans_le (min_le_right _ _)
      obtain ⟨o1, o2⟩ := ok k k1 a1
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = i then
          ex v h a b c i - De v h a b - 2 * k else
          (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := ⟨_, rfl⟩
      have si : s i = ex v h a b c i - De v h a b - 2 * k := by simp [hs]
      have so : ∀ t, t ≠ i → s t =
          (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := fun t q => by
        simp [hs, q]
      have tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k := by
        rw [sum_three (f := s) i1 i2 i12, si, so j1 i1.symm, so j2 i2.symm]; ring
      have kk : 0 ≤ k := by linarith
      have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * k + s t := by
        intro t
        by_cases q : t = i
        · rw [q, si]; linarith
        · rw [so t q]
          have : ex v h a b c t ≤ De v h a b := by
            fin_cases t
            exacts [e3.trans e2, e2, le_rfl]
          linarith
      obtain ⟨x, mx, xh, -, xp⟩ := mk H T k s kk (by linarith)
        ⟨i, _, so, o1, by rw [si]; exact o2⟩ tot rho
      have xi : x (P a b c i) = v {h, P a b c i} - (lv v h + k) := by
        rw [xp i, si]; ring
      refine ⟨x, Or.inl (Or.inl mx), ?_⟩
      rw [ji] at zj
      exact dom_pair (hp i) (by rw [xh, xi]; linarith) (by rw [xh]; linarith)
        (by rw [xi]; linarith)
    have nt' : ¬ ((j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b → lv v h + Ex v h {h, b, c} ≤ z h) ∧
        (j = c → lv v h + EE v h a b c ≤ z h)) := fun ⟨q1, q2, q3⟩ =>
      nt (thrC H T (z h) j lz q1 q2 q3 jm)
    rcases jm with r | r | r | r
    · have low : z h < lv v h + Ex v h {h, a, c} := by
        refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_, fun q' => ?_⟩
        · exact absurd (r.symm.trans q') ab
        · exact absurd (r.symm.trans q') ac
      refine use 0 1 2 (by decide) (by decide) (by decide) (r.trans P0.symm)
        (Ex v h {h, a, c}) (by linarith) le_rfl (fun k k1 k2 => ?_)
      rw [x0, dd, E]
      constructor <;> linarith
    · have low : z h < lv v h + Ex v h {h, b, c} := by
        refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun _ => q, fun q' => ?_⟩
        · rcases q' with q' | q'
          · exact absurd (q'.symm.trans r) ab
          · exact absurd (r.symm.trans q') bd
        · exact absurd (r.symm.trans q') bc
      refine use 1 0 2 (by decide) (by decide) (by decide) (r.trans P1.symm)
        (Ex v h {h, b, c}) (by linarith) e3 (fun k k1 k2 => ?_)
      rw [x1, dd, E]
      constructor <;> linarith
    · have low : z h < lv v h + EE v h a b c := by
        refine not_le.1 fun q => nt' ⟨fun q' => ?_, fun q' => ?_, fun _ => q⟩
        · rcases q' with q' | q'
          · exact absurd (q'.symm.trans r) ac
          · exact absurd (r.symm.trans q') cd
        · exact absurd (q'.symm.trans r) bc
      refine use 2 0 1 (by decide) (by decide) (by decide) (r.trans P2'.symm)
        (EE v h a b c) (by linarith) (by rw [E]; linarith) (fun k k1 k2 => ?_)
      rw [x2, dd]
      constructor <;> linarith
    · -- the fourth partner: `x(hd) = v(hd)` on all of `W`
      have low : z h < lv v h + Ex v h {h, a, c} := by
        refine not_le.1 fun q => nt' ⟨fun _ => q, fun q' => ?_, fun q' => ?_⟩
        · exact absurd (q'.symm.trans r) bd
        · exact absurd (q'.symm.trans r) cd
      rw [r] at zj
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min (show z h - lv v h < Ex v h {h, a, c} by linarith)
          (show z h - lv v h < v {h, d} - z d - lv v h by linarith))
      have a1 := k2.trans_le (min_le_left _ _)
      have a2 := k2.trans_le (min_le_right _ _)
      have kk : 0 ≤ k := by linarith
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = 0 then
          Ex v h {h, b, c} - Ex v h {h, a, b} - 2 * k else (Ex v h {h, a, c} - k) / 2 := ⟨_, rfl⟩
      have s0 : s 0 = Ex v h {h, b, c} - Ex v h {h, a, b} - 2 * k := by simp [hs]
      have s1 : s 1 = (Ex v h {h, a, c} - k) / 2 := by simp [hs]
      have s2 : s 2 = (Ex v h {h, a, c} - k) / 2 := by simp [hs]
      have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * k + s t := by
        intro t
        fin_cases t <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [x0, dd, s0]; linarith
        · rw [x1, dd, s1]; linarith
        · rw [x2, dd, s2]; linarith
      obtain ⟨x, mx, xh, xd, -⟩ := mk H T k s kk a1.le
        ⟨0, (Ex v h {h, a, c} - k) / 2, fun i q => by simp [hs, q], by linarith,
          by rw [s0]; linarith⟩ (by rw [s0, s1, s2, E]; ring) rho
      exact ⟨x, Or.inl (Or.inl mx), dom_pair hd (by rw [xh, xd]; linarith) (by rw [xh]; linarith)
        (by rw [xd]; linarith)⟩
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z (P a b c 0) + z (P a b c 1) + z (P a b c 2) + z d = 1 := by
      rw [← sum_partners n z, hz.1, H.univ]
    have L := lv_le h _ (lz h)
    obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
    have k00 : 0 ≤ k0 := by linarith
    obtain ⟨sig, hsig⟩ : ∃ w : Fin 3 → ℝ, w = fun i => z h + z (P a b c i) - v {h, P a b c i} :=
      ⟨_, rfl⟩
    have sige : ∀ i, sig i = z h + z (P a b c i) - v {h, P a b c i} := fun i => by rw [hsig]
    have sig0 : ∀ i, 0 ≤ sig i := fun i => by rw [sige]; linarith [P2 h _ (hp i)]
    obtain ⟨r, hr⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; linarith [P2 h d hd]
    have total : sig 0 + sig 1 + sig 2 + r = De v h a b + 3 * k0 := by
      have f3 := F.f3
      have dD := F.dD
      rw [sige, sige, sige, dd, P0, P1, P2'] at *
      linarith
    -- the couple through which `h` is unsafe
    have uns : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        k0 + sig i < ex v h a b c j + ex v h a b c l - De v h a b := by
      by_contra cn
      apply ns
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      have bmax : ∀ U ∈ tri h, Ex v h U ≤ 3 * (lv v h - fv v h) := by
        intro U hU
        have d0 : fv v h ≤ lv v h := le_max_left _ _
        by_cases q : 0 < Ex v h U
        · rcases T.only U hU q with r' | r' | r' <;> rw [r']
          · exact F.dD.le
          · exact e2.trans F.dD.le
          · exact (e3.trans e2).trans F.dD.le
        · linarith [not_lt.1 q]
      have good : ∀ U ∈ tri h, ∀ U' ∈ tri h, ¬ (0 < Ex v h U ∧ 0 < Ex v h U') →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
        intro U hU U' hU' nb
        by_cases q : 0 < Ex v h U
        · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
          linarith [bmax U hU]
        · linarith [bmax U' hU', not_lt.1 q]
      -- a bad triple of `h` has two of `a`, `b`, `c` as partners
      have inK : ∀ x y : Fin 5, [h, x, y].Nodup → 0 < Ex v h {h, x, y} →
          (∃ i, x = P a b c i) ∧ (∃ i, y = P a b c i) := by
        intro x y nd q
        have nd0 := nd
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nd0
        obtain ⟨⟨hx, hy⟩, xy⟩ := nd0
        have key : ∀ w : Fin 5, w ∈ ({h, x, y} : Finset (Fin 5)) → h ≠ w →
            ({h, x, y} : Finset (Fin 5)) = {h, a, b} ∨ ({h, x, y} : Finset (Fin 5)) = {h, a, c} ∨
              ({h, x, y} : Finset (Fin 5)) = {h, b, c} → ∃ i, w = P a b c i := by
          intro w mw hw q'
          have : w = a ∨ w = b ∨ w = c := by
            rcases q' with q' | q' | q' <;> rw [q'] at mw <;>
              simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hw, false_or] at mw
            · exact mw.elim Or.inl (fun e => Or.inr (Or.inl e))
            · exact mw.elim Or.inl (fun e => Or.inr (Or.inr e))
            · exact Or.inr mw
          rcases this with e | e | e
          exacts [⟨0, e⟩, ⟨1, e⟩, ⟨2, e⟩]
        have o := T.only _ (tm x y nd) q
        exact ⟨key x (by simp) hx o, key y (by simp) hy o⟩
      have d0 : fv v h ≤ lv v h := le_max_left _ _
      refine ⟨fun j k x o nn Se => ?_, fun j k x o nn Se => ?_,
        fun j k x o nn Se => ?_⟩
      all_goals
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
      -- disjoint partner pairs are never both bad
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm x o (by simp [hx, ho, xo])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          obtain ⟨⟨i1, r1⟩, ⟨i2, r2⟩⟩ := inK j k (by simp [hj, hk, jk]) q
          obtain ⟨⟨i3, r3⟩, ⟨i4, r4⟩⟩ := inK x o (by simp [hx, ho, xo]) q'
          have : ∀ i1 i2 i3 i4 : Fin 3, i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 →
              i3 ≠ i4 → False := fun _ _ _ _ _ _ _ _ _ _ => by omega
          exact this i1 i2 i3 i4 (fun e => jk (by rw [r1, r2, e]))
            (fun e => jx (by rw [r1, r3, e])) (fun e => jo (by rw [r1, r4, e]))
            (fun e => kx (by rw [r2, r3, e])) (fun e => ko (by rw [r2, r4, e]))
            (fun e => xo (by rw [r3, r4, e]))
        linarith
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm j o (by simp [hj, ho, jo])
        have Pj := P2 h j hj
        by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
        swap
        · have := good _ m1 _ m2 q
          linarith
        obtain ⟨⟨i, ri⟩, ⟨i2, r2⟩⟩ := inK j k (by simp [hj, hk, jk]) q.1
        obtain ⟨-, ⟨i3, r3⟩⟩ := inK j o (by simp [hj, ho, jo]) q.2
        have ii2 : i ≠ i2 := fun e => jk (by rw [ri, r2, e])
        have ii3 : i ≠ i3 := fun e => jo (by rw [ri, r3, e])
        have i23 : i2 ≠ i3 := fun e => ko (by rw [r2, r3, e])
        have q1 : Ex v h {h, j, k} = ex v h a b c i3 := by
          rw [ri, r2]; exact ex_tri ii3.symm i23.symm ii2
        have q2 : Ex v h {h, j, o} = ex v h a b c i2 := by
          rw [ri, r3]; exact ex_tri ii2.symm i23 ii3
        have big : ex v h a b c i3 + ex v h a b c i2 - De v h a b ≤ k0 + sig i :=
          not_lt.1 fun c' => cn ⟨i, i3, i2, ii3, ii2, i23.symm, c'⟩
        have dD := F.dD
        rw [q1, q2]
        rw [sige, ← ri] at big
        rw [dd] at big
        linarith
      · have m1 := tm j x (by simp [hj, hx, jx])
        have m2 := tm k o (by simp [hk, ho, ko])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          obtain ⟨⟨i1, r1⟩, ⟨i2, r2⟩⟩ := inK j x (by simp [hj, hx, jx]) q
          obtain ⟨⟨i3, r3⟩, ⟨i4, r4⟩⟩ := inK k o (by simp [hk, ho, ko]) q'
          have : ∀ i1 i2 i3 i4 : Fin 3, i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 →
              i3 ≠ i4 → False := fun _ _ _ _ _ _ _ _ _ _ => by omega
          exact this i1 i2 i3 i4 (fun e => jx (by rw [r1, r2, e]))
            (fun e => jk (by rw [r1, r3, e])) (fun e => jo (by rw [r1, r4, e]))
            (fun e => kx (by rw [r3, r2, e])) (fun e => xo (by rw [r2, r4, e]))
            (fun e => ko (by rw [r3, r4, e]))
        linarith
    -- the dominating point
    obtain ⟨i0, j0, l0, i0j, i0l, j0l, lt⟩ := uns
    obtain ⟨FF, hFF⟩ : ∃ w, w = EE v h a b c - 3 * k0 := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ w : Fin 3 → ℝ, w = fun i => ex v h a b c i + sig i - De v h a b - 2 * k0 :=
      ⟨_, rfl⟩
    have Ae : ∀ i, A i = ex v h a b c i + sig i - De v h a b - 2 * k0 := fun i => by rw [hA]
    have es := ex_sum v h a b c
    have Asum : A 0 + A 1 + A 2 = FF - r := by rw [Ae, Ae, Ae]; linarith
    have exD : ∀ t, ex v h a b c t ≤ De v h a b := by
      intro t; fin_cases t
      exacts [e3.trans e2, e2, le_rfl]
    have below : A i0 < FF := by
      have := sum_three (f := ex v h a b c) i0j i0l j0l
      rw [Ae]; linarith
    have k0e : k0 < Ex v h {h, a, c} := by
      have two : ex v h a b c j0 + ex v h a b c l0 - De v h a b ≤ Ex v h {h, a, c} := by
        have : ∀ j l : Fin 3, j ≠ l →
            ex v h a b c j + ex v h a b c l - De v h a b ≤ Ex v h {h, a, c} := by
          intro j l q
          fin_cases j <;> fin_cases l <;> simp at q <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x0, x1, x2, dd] <;>
            linarith
        exact this j0 l0 j0l
      linarith [sig0 i0]
    obtain ⟨i1, i2, i3, i12, i13, i23, o1, o2⟩ := order A
    have A1F : A i1 < FF := by
      have : A i1 ≤ A i0 := by
        have : ∀ t : Fin 3, t = i1 ∨ t = i2 ∨ t = i3 := by
          intro t
          have : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
          exact this i1 i2 i3 t i12 i13 i23
        rcases this i0 with q | q | q <;> rw [q]
        exacts [o1, o1.trans o2]
      linarith
    have Asum' : A i1 + A i2 + A i3 = FF - r := by
      rw [← sum_three (f := A) i12 i13 i23]; exact Asum
    -- `x` exceeds `z` at `h` and at the partner `i` if `s i > A i - eta`
    have zp : ∀ i, z (P a b c i) = v {h, P a b c i} +
        (De v h a b - ex v h a b c i + 2 * k0 + A i) - z h := fun i => by
      rw [Ae, sige]; ring
    have zsi : ∀ i, 0 ≤ De v h a b - ex v h a b c i + 2 * k0 + A i := fun i => by
      have := sig0 i
      rw [Ae]; linarith
    have finish : ∀ (eta : ℝ) (s : Fin 3 → ℝ), 0 < eta → eta < Ex v h {h, a, c} - k0 →
        (∃ (t : Fin 3) (mu : ℝ), (∀ i, i ≠ t → s i = mu) ∧ 0 ≤ mu ∧ s t ≤ 0) →
        s 0 + s 1 + s 2 = EE v h a b c - 3 * (k0 + eta) →
        A i1 - eta < s i1 → A i2 - eta < s i2 → 0 ≤ s i3 →
        ∃ x ∈ (W v h a b c d ∪ Low) ∪ VNM.core v, VNM.Dominates v x z := by
      intro eta s eta0 eta1 two tot g1 g2 g3
      have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * (k0 + eta) + s t := by
        intro t
        have : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
        rcases this i1 i2 i3 t i12 i13 i23 with q | q | q <;> rw [q]
        · linarith [zsi i1]
        · linarith [zsi i2]
        · linarith [exD i3]
      obtain ⟨x, mx, xh, -, xp⟩ := mk H T (k0 + eta) s (by linarith) (by linarith) two tot rho
      refine ⟨x, Or.inl (Or.inl mx), dom_T H T i13.symm i23.symm i12 tot xh xp g3
        (by rw [xh]; linarith) ?_ ?_⟩
      · rw [zp i1, xp i1]; linarith
      · rw [zp i2, xp i2]; linarith
    by_cases pos : 0 < A i1
    · -- `a_1 > 0`
      have a2 : A i2 < FF / 2 := by linarith
      obtain ⟨eta, eta0, eta1⟩ := exists_between (show (0:ℝ) <
          min (Ex v h {h, a, c} - k0) (min (FF - 2 * A i2) (FF / 3)) from
        lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      have b1 := eta1.trans_le (min_le_left _ _)
      have b2 := eta1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have b3 := eta1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = i3 then 0 else (FF - 3 * eta) / 2 :=
        ⟨_, rfl⟩
      have s3 : s i3 = 0 := by simp [hs]
      have s1 : s i1 = (FF - 3 * eta) / 2 := by simp [hs, i13]
      have s2 : s i2 = (FF - 3 * eta) / 2 := by simp [hs, i23]
      refine finish eta s eta0 b1 ⟨i3, (FF - 3 * eta) / 2, fun t q => by simp [hs, q],
        by linarith, by rw [s3]⟩ ?_ (by rw [s1]; linarith) (by rw [s2]; linarith) (by rw [s3])
      rw [sum_three (f := s) i12 i13 i23, s1, s2, s3]; linarith
    have neg := not_lt.1 pos
    by_cases slack : 0 < FF - A i1 - 2 * A i2
    · -- `a_1 <= 0`, with room
      obtain ⟨eta, eta0, eta1⟩ := exists_between (show (0:ℝ) <
          min (Ex v h {h, a, c} - k0) ((FF - A i1) / 4) from
        lt_min (by linarith) (by linarith))
      have b1 := eta1.trans_le (min_le_left _ _)
      have b2 := eta1.trans_le (min_le_right _ _)
      obtain ⟨t, t0, t1⟩ := exists_between (show (0:ℝ) <
          min (eta / 2) (FF - A i1 - 2 * A i2) from lt_min (by linarith) slack)
      have c1 := t1.trans_le (min_le_left _ _)
      have c2 := t1.trans_le (min_le_right _ _)
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun q => if q = i1 then A i1 - eta + t
          else (FF - A i1 - 2 * eta - t) / 2 := ⟨_, rfl⟩
      have s1 : s i1 = A i1 - eta + t := by simp [hs]
      have s2 : s i2 = (FF - A i1 - 2 * eta - t) / 2 := by simp [hs, i12.symm]
      have s3 : s i3 = (FF - A i1 - 2 * eta - t) / 2 := by simp [hs, i13.symm]
      refine finish eta s eta0 b1 ⟨i1, (FF - A i1 - 2 * eta - t) / 2, fun q w => by simp [hs, w],
        by linarith, by rw [s1]; linarith⟩ ?_ (by rw [s1]; linarith) (by rw [s2]; linarith)
        (by rw [s3]; linarith)
      rw [sum_three (f := s) i12 i13 i23, s1, s2, s3]; linarith
    · -- `r = 0` and `a_2 = a_3`: `z` is on `W`
      exfalso
      apply zK
      have R : r = 0 := by linarith [not_lt.1 slack]
      have E23 : A i2 = A i3 := by linarith [not_lt.1 slack]
      have A2 : A i2 = (FF - A i1) / 2 := by linarith
      refine Or.inl ⟨hz, k0, A, k00, k0e.le, ⟨i1, (FF - A i1) / 2, fun t q => ?_, by linarith, neg⟩,
        by rw [Asum, R, hFF]; ring, by linarith, by linarith, fun i => ⟨zsi i, zp i⟩⟩
      have : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
      rcases this i1 i2 i3 t i12 i13 i23 with w | w | w
      · exact absurd w q
      · rw [w]; exact A2
      · rw [w, ← E23]; exact A2

end W3

namespace ND

theorem atHi (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {u : Fin 5 → ℝ}
    (hu : u ∈ Hi v h) :
    ∃ B U sp sq sr : ℝ, At v h a b c d u B U sp sq sr ∧ B ≤ U ∧
      Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
        (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := W3.facts H T
  have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have tot : u h + u a + u b + u c + u d = 1 := by rw [← sum5 u n, hu.1.1, H.univ]
  have gh := high_level H hu
  have pr : ∀ j, h ≠ j → v {h, j} ≤ u h + u j := hu.2.1
  have pa := pr a ha
  have pb := pr b hb
  have pc := pr c hc
  have pd := pr d hd
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have t1 := hu.2.2 a b nab
  have t2 := hu.2.2 a c nac
  have t3 := hu.2.2 b c nbc
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebc := F.Ebc
  refine ⟨lv v h - u h, u d - v {h, d} + lv v h, u c - v {h, c} + lv v h,
    u b - v {h, b} + lv v h - (Ex v h {h, a, b} - Ex v h {h, a, c}),
    u a - v {h, a} + lv v h - (Ex v h {h, a, b} - Ex v h {h, b, c}),
    ⟨by ring, by ring, by ring, by ring, by ring⟩, by linarith, by linarith,
    Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩⟩

theorem own_gen_hi (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (In : ℝ → ℝ → ℝ → ℝ → Prop) (Low : Set (Fin 5 → ℝ))
    (low : ∀ u ∈ Low, ∃ m sp sq sr, In m sp sq sr ∧ At v h a b c d u m 0 sp sq sr)
    (pos : ∀ m sp sq sr, In m sp sq sr → 0 ≤ m ∧ 0 ≤ sp ∧
      0 ≤ sq + (Ex v h {h, a, b} - Ex v h {h, a, c}) ∧
      0 ≤ sr + (Ex v h {h, a, b} - Ex v h {h, b, c}))
    (up : ∀ B sp sq sr m yp yq yr,
      Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
        (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr → In m yp yq yr → B < m →
      Tri (W3.EE v h a b c) B sp sq sr yp yq yr → False)
    (ll : ∀ m sp sq sr k yp yq yr, In m sp sq sr → In k yp yq yr → m < k →
      Coal (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
        (Ex v h {h, a, b} - Ex v h {h, b, c}) m sp sq sr yp yq yr → False) :
    OwnHi v h (W3.W v h a b c d ∪ Low) := by
  intro x hx y hy S hS le gt
  have q0 : 0 ≤ Ex v h {h, a, b} - Ex v h {h, a, c} := by linarith [T.le1]
  have qr : Ex v h {h, a, b} - Ex v h {h, a, c} ≤ Ex v h {h, a, b} - Ex v h {h, b, c} := by
    linarith [T.le2]
  -- a point of the core or of `W`
  have upper : x ∈ Hi v h ∨ x ∈ W3.W v h a b c d →
      ∃ B U sp sq sr, At v h a b c d x B U sp sq sr ∧ (U ≤ B → U ≤ 0) ∧
        Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
          (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr := by
    rintro (q | q)
    · obtain ⟨B, U, sp, sq, sr, A, -, u⟩ := atHi H T q
      exact ⟨B, U, sp, sq, sr, A, fun k => k.trans u.1, u⟩
    · obtain ⟨B, sp, sq, sr, B0, A, s⟩ := atW q
      exact ⟨B, B, sp, sq, sr, A, fun _ => B0, B0, Or.inr s⟩
  have X : (∃ B U sp sq sr, At v h a b c d x B U sp sq sr ∧ (U ≤ B → U ≤ 0) ∧
        Up (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
          (Ex v h {h, a, b} - Ex v h {h, b, c}) B sp sq sr) ∨
      (∃ m sp sq sr, In m sp sq sr ∧ At v h a b c d x m 0 sp sq sr) := by
    rcases hx with q | q | q
    · obtain ⟨B, U, sp, sq, sr, A, u0, u⟩ := upper (Or.inl q)
      exact Or.inl ⟨B, U, sp, sq, sr, A, u0, u⟩
    · obtain ⟨B, U, sp, sq, sr, A, u0, u⟩ := upper (Or.inr q)
      exact Or.inl ⟨B, U, sp, sq, sr, A, u0, u⟩
    · exact Or.inr (low x q)
  rcases hy with yW | yL
  · obtain ⟨C, yp, yq, yr, C0, Ay, ys⟩ := atW yW
    rcases X with ⟨B, U, sp, sq, sr, Ax, -, u⟩ | ⟨m, sp, sq, sr, I, Ax⟩
    · obtain ⟨lt, t | ⟨c, -⟩⟩ := coal H T Ax Ay S hS le gt
      · exact upW q0 qr u ys lt C0 t
      · linarith
    · obtain ⟨lt, -⟩ := coal H T Ax Ay S hS le gt
      linarith [(pos _ _ _ _ I).1]
  · obtain ⟨k, yp, yq, yr, J, Ay⟩ := low y yL
    have P := pos _ _ _ _ J
    rcases X with ⟨B, U, sp, sq, sr, Ax, u0, u⟩ | ⟨m, sp, sq, sr, I, Ax⟩
    · obtain ⟨lt, t | ⟨-, t | ⟨p1, p2⟩⟩⟩ := coal H T Ax Ay S hS le gt
      · exact up _ _ _ _ _ _ _ _ u J lt t
      · have B0 := u.1
        rcases t with t | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · exact up _ _ _ _ _ _ _ _ u J lt t
        all_goals linarith [P.2.1, P.2.2.1, P.2.2.2]
      · linarith [u0 p2]
    · obtain ⟨lt, t | ⟨-, t | ⟨p1, p2⟩⟩⟩ := coal H T Ax Ay S hS le gt
      · exact ll _ _ _ _ _ _ _ _ I J lt (Or.inl t)
      · exact ll _ _ _ _ _ _ _ _ I J lt t
      · linarith

end ND

theorem weakD (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : 0 ≤ W3.EE v h a b c) : Weak v h (W3.W v h a b c d ∪ D3.Low v h a b c d) :=
  W3.weak_W H T _ fun z hz zK nl =>
    D3.lower_D H T hE _ (fun x m => Or.inr m) z hz (fun m => zK (Or.inr m)) nl

theorem weakN (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) : Weak v h (W3.W v h a b c d ∪ N3.Low v h a b c d) :=
  W3.weak_W H T _ fun z hz zK nl =>
    N3.lower_N H T hE _ (fun x m => Or.inr m) z hz (fun m => zK (Or.inr m)) nl

/-- **Type D without H1**: `W`, the lower pieces and the sets `Zp`. -/
theorem propsD0 (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : 0 ≤ W3.EE v h a b c) :
    Props v h ((W3.W v h a b c d ∪ D3.Low v h a b c d) ∪ Zs v h) :=
  propsH H (weakD H T hE)

/-- **Type N without H1**: `W`, the lower pieces and the sets `Zp`. -/
theorem propsN0 (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) :
    Props v h ((W3.W v h a b c d ∪ N3.Low v h a b c d) ∪ Zs v h) :=
  propsH H (weakN H T hE)

/-- (I1) with the dominators taken from `Hi`. -/
theorem ownD_hi (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : 0 ≤ W3.EE v h a b c) :
    OwnHi v h (W3.W v h a b c d ∪ D3.Low v h a b c d) := by
  have c0 : 0 ≤ W3.EE v h a b c / 2 := by linarith
  have q0 : 0 ≤ Ex v h {h, a, b} - Ex v h {h, a, c} := by linarith [T.le1]
  have qr : Ex v h {h, a, b} - Ex v h {h, a, c} ≤ Ex v h {h, a, b} - Ex v h {h, b, c} := by
    linarith [T.le2]
  have two : W3.EE v h a b c = 2 * (W3.EE v h a b c / 2) := by ring
  refine ND.own_gen_hi H T (D3.InD (W3.EE v h a b c / 2) (Ex v h {h, a, b} - Ex v h {h, a, c})
    (Ex v h {h, a, b} - Ex v h {h, b, c})) _ ?_ ?_ ?_ ?_
  · rintro u ⟨-, m, sp, sq, sr, -, I, f1, f5, f4, f3, f2⟩
    exact ⟨m, sp, sq, sr, I, f1, by rw [f5, add_zero], f4, f3, f2⟩
  · intro m sp sq sr I
    have := I.sum c0 q0 qr
    exact ⟨I.1, this.2⟩
  · intro B sp sq sr m yp yq yr x y lt t
    rw [two] at x t
    exact ND.upD c0 q0 qr x y lt t
  · intro m sp sq sr k yp yq yr I J lt t
    have F := ND.freeD c0 q0 qr J
    have tot := (I.sum c0 q0 qr).1
    rcases t with (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · exact F.pq _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.qr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.pr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.hp _ _ _ _ I lt ‹_› ‹_›
    · exact F.hq _ _ _ _ I lt ‹_› ‹_›
    · exact F.hr _ _ _ _ I lt ‹_› ‹_›

/-- (I1) with the dominators taken from `Hi`. -/
theorem ownN_hi (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) :
    OwnHi v h (W3.W v h a b c d ∪ N3.Low v h a b c d) := by
  have P : N3.Par (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
      (Ex v h {h, a, b} - Ex v h {h, b, c}) (Ex v h {h, b, c} / 3) (Ex v h {h, a, c} / 3)
      ((2 * Ex v h {h, a, b} - Ex v h {h, a, c} / 3) / 3) := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := T.bbc
    have := T.le1
    have := T.le2
    constructor <;> linarith
  refine ND.own_gen_hi H T (N3.InN (W3.EE v h a b c) (Ex v h {h, a, b} - Ex v h {h, a, c})
    (Ex v h {h, a, b} - Ex v h {h, b, c}) (Ex v h {h, b, c} / 3) (Ex v h {h, a, c} / 3)
    ((2 * Ex v h {h, a, b} - Ex v h {h, a, c} / 3) / 3)) _ ?_ ?_ ?_ ?_
  · rintro u ⟨-, m, sp, sq, sr, -, I, f1, f5, f4, f3, f2⟩
    exact ⟨m, sp, sq, sr, I, f1, by rw [f5, add_zero], f4, f3, f2⟩
  · intro m sp sq sr I
    have := I.sum P
    exact ⟨I.1, this.2⟩
  · intro B sp sq sr m yp yq yr x y lt t
    exact ND.upN P x y lt t
  · intro m sp sq sr k yp yq yr I J lt t
    have F := ND.freeN P J
    have tot := (I.sum P).1
    rcases t with (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · exact F.pq _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.qr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.pr _ _ _ _ I lt ‹_› ‹_› (by linarith)
    · exact F.hp _ _ _ _ I lt ‹_› ‹_›
    · exact F.hq _ _ _ _ I lt ‹_› ‹_›
    · exact F.hr _ _ _ _ I lt ‹_› ‹_›

theorem ownD0 (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : 0 ≤ W3.EE v h a b c) :
    OwnStable v h ((W3.W v h a b c d ∪ D3.Low v h a b c d) ∪ Zs v h) :=
  ownH H (ownD_hi H T hE)

theorem ownN0 (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) :
    OwnStable v h ((W3.W v h a b c d ∪ N3.Low v h a b c d) ∪ Zs v h) :=
  ownH H (ownN_hi H T hE)

end VNM.Tops

#print axioms VNM.Tops.propsD0
#print axioms VNM.Tops.propsN0
#print axioms VNM.Tops.ownD0
#print axioms VNM.Tops.ownN0
