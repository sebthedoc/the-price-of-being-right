import TypeN5
import TypeM5

/-!
# The tail type: external side ([21], [30], [82])

Bad triples of `h`: a triangle `hab`, `hac`, `hbc` and the pendant `hcd`.  Pieces: `W` and the
lower pieces of type N, and `Z`.  `lowerT`, `b1T`, `b2T` are the proofs of `TypeN5` and `TypeW5`
with the threshold conditions as hypotheses and without core points among the dominators; they are
applied to the game in which `v(hcd)` is lowered.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace N3

theorem lowerT (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (hE : W3.EE v h a b c < 0) (K : Set (Fin 5 → ℝ)) (sub : Low v h a b c d ⊆ K) :
    ∀ z ∈ VNM.imputations v, z ∉ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ K, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := W3.facts H T
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have zg : z h < lv v h := not_le.1 fun q => nl ((lev_lv h).mono q)
  have e2 := T.le1
  have e3 := T.le2
  have e30 := T.bbc
  have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  obtain ⟨c0, hc0⟩ : ∃ w, w = W3.EE v h a b c := ⟨_, rfl⟩
  obtain ⟨dq, hdq⟩ : ∃ w, w = Ex v h {h, a, b} - Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨dr, hdr⟩ : ∃ w, w = Ex v h {h, a, b} - Ex v h {h, b, c} := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ w, w = Ex v h {h, b, c} / 3 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ w, w = Ex v h {h, a, c} / 3 := ⟨_, rfl⟩
  obtain ⟨HH, hHH⟩ : ∃ w, w = (2 * Ex v h {h, a, b} - Ex v h {h, a, c} / 3) / 3 := ⟨_, rfl⟩
  have P : N3.Par c0 dq dr al be HH := by
    have := T.bbc
    constructor <;> linarith
  -- a point of the pieces
  have mk : ∀ m sp sq sr : ℝ, m ≤ lv v h → InN c0 dq dr al be HH m sp sq sr →
      ∃ x ∈ Low v h a b c d, x h = lv v h - m ∧ x d = v {h, d} - lv v h ∧
        x c = v {h, c} - lv v h + sp ∧ x b = v {h, b} - lv v h + (sq + dq) ∧
        x a = v {h, a} - lv v h + (sr + dr) := by
    intro m sp sq sr mg I
    obtain ⟨tot, p0, q1, r1⟩ := I.sum P
    obtain ⟨f1, f2, f3, f4, f5⟩ := pt_vals n (lv v h - m) (v {h, a} - lv v h + (sr + dr))
      (v {h, b} - lv v h + (sq + dq)) (v {h, c} - lv v h + sp) (v {h, d} - lv v h)
    refine ⟨_, ⟨imp_of H n _ ?_ ?_ ?_ ?_ ?_ ?_, m, sp, sq, sr, mg, by rw [← hc0, ← hdq, ← hdr, ← hHH, ← hal, ← hbe]; exact I,
      f1, f5, f4, by rw [f3, hdq], by rw [f2, hdr]⟩, f1, f5, f4, f3, f2⟩
    · rw [f1, f2, f3, f4, f5]
      have f3' := F.f3
      have dD := F.dD
      linarith
    · rw [f1]; linarith
    · rw [f2]; linarith [F.wa, F.g1]
    · rw [f3]; linarith [F.wb, F.g1]
    · rw [f4]; linarith [F.wc, F.g1]
    · rw [f5]; linarith [F.wd, F.g1]
  have done : ∀ x ∈ Low v h a b c d, VNM.Dominates v x z →
      ∃ x ∈ K, VNM.Dominates v x z := fun x m q => ⟨x, sub m, q⟩
  obtain ⟨bb, hbb⟩ : ∃ w, w = lv v h - z h := ⟨_, rfl⟩
  have b0 : 0 < bb := by linarith
  have bg : bb ≤ lv v h := by linarith [z0 h]
  -- the fourth partner
  by_cases u : z d < v {h, d} - lv v h
  · have I : InN c0 dq dr al be HH 0 0 0 c0 := by
      obtain ⟨E0, q0, qr, s0, a3, b3, h3⟩ := P
      exact ⟨le_rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by ring, by linarith, by linarith,
        by linarith, by linarith, by linarith⟩))⟩
    obtain ⟨x, mx, f1, f5, -⟩ := mk 0 0 0 c0 F.g0 I
    exact done x mx (dom_pair hd (by rw [f1, f5]; linarith) (by rw [f1]; linarith)
      (by rw [f5]; exact u))
  have u := not_lt.1 u
  obtain ⟨tp, htp⟩ : ∃ w, w = z c - v {h, c} + lv v h := ⟨_, rfl⟩
  obtain ⟨tq, htq⟩ : ∃ w, w = z b - v {h, b} + lv v h - dq := ⟨_, rfl⟩
  obtain ⟨tr, htr⟩ : ∃ w, w = z a - v {h, a} + lv v h - dr := ⟨_, rfl⟩
  have total : tp + tq + tr = c0 + bb - (z d - v {h, d} + lv v h) := by
    have f3' := F.f3
    have dD := F.dD
    linarith
  have tle : tp + tq + tr ≤ c0 + bb := by linarith
  by_contra nd
  apply zK
  -- nothing dominates, so no piece point does
  have no : ∀ x ∈ Low v h a b c d, VNM.Dominates v x z → False := fun x m q => nd (done x m q)
  have es := W3.ex_sum v h a b c
  have x_ab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + Ex v h {h, a, b} := by
    have := F.Eab; linarith
  have x_ac : v {h, a, c} = v {h, a} + v {h, c} - lv v h + Ex v h {h, a, c} := by
    have := F.Eac; linarith
  have x_bc : v {h, b, c} = v {h, b} + v {h, c} - lv v h + Ex v h {h, b, c} := by
    have := F.Ebc; linarith
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have pairD : ∀ (j : Fin 5) (x : Fin 5 → ℝ) (m : ℝ), h ≠ j → m < bb → x h = lv v h - m →
      ∀ y : ℝ, x j = v {h, j} - lv v h + y → y ≤ m → z j - v {h, j} + lv v h < y →
      VNM.Dominates v x z := by
    intro j x m hj mb f1 y fj ym yz
    exact dom_pair hj (by rw [f1, fj]; linarith) (by rw [f1]; linarith) (by rw [fj]; linarith)
  have Fr : Free c0 dq dr al be HH bb tp tq tr := by
    refine
      { pq := fun m sp sq sr I mb l1 l2 l3 => ?_, pr := fun m sp sq sr I mb l1 l2 l3 => ?_,
        qr := fun m sp sq sr I mb l1 l2 l3 => ?_, hp := fun m sp sq sr I mb l1 l2 => ?_,
        hq := fun m sp sq sr I mb l1 l2 => ?_, hr := fun m sp sq sr I mb l1 l2 => ?_ }
    all_goals
      obtain ⟨x, mx, f1, f5, f4, f3, f2⟩ := mk m sp sq sr (by linarith) I
      have tot := (I.sum P).1
      refine no x mx ?_
    · -- through `hbc` (the triple without `r = a`)
      exact dom_triple nbc (by rw [f1, f3, f4]; linarith) (by rw [f1]; linarith)
        (by rw [f3]; linarith) (by rw [f4]; linarith)
    · exact dom_triple nac (by rw [f1, f2, f4]; linarith) (by rw [f1]; linarith)
        (by rw [f2]; linarith) (by rw [f4]; linarith)
    · exact dom_triple nab (by rw [f1, f2, f3]; linarith) (by rw [f1]; linarith)
        (by rw [f2]; linarith) (by rw [f3]; linarith)
    · exact pairD c x m hc mb f1 sp f4 l2 (by linarith)
    · exact pairD b x m hb mb f1 (sq + dq) f3 l2 (by linarith)
    · exact pairD a x m ha mb f1 (sr + dr) f2 l2 (by linarith)
  obtain ⟨I, tot⟩ := core_L P b0 tle Fr
  have zd : z d = v {h, d} - lv v h := by linarith
  refine ⟨hz, bb, tp, tq, tr, bg, by rw [← hc0, ← hdq, ← hdr, ← hHH, ← hal, ← hbe]; exact I, by linarith, zd,
    by linarith, by rw [← hdq]; linarith, by rw [← hdr]; linarith⟩

end N3

namespace W3

set_option maxHeartbeats 2000000 in
theorem b1T (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (Low : Set (Fin 5 → ℝ)) (j : Fin 5) (jh : j ≠ h) (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (zj : z h + z j < v {h, j}) (lz : Lev v h (z h))
    (nt' : ¬ ((j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b → lv v h + Ex v h {h, b, c} ≤ z h) ∧
        (j = c → lv v h + EE v h a b c ≤ z h))) :
    ∃ x ∈ W v h a b c d ∪ Low, VNM.Dominates v x z := by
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
      ∃ x ∈ W v h a b c d ∪ Low, VNM.Dominates v x z := by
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
    refine ⟨x, Or.inl mx, ?_⟩
    rw [ji] at zj
    exact dom_pair (hp i) (by rw [xh, xi]; linarith) (by rw [xh]; linarith)
      (by rw [xi]; linarith)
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
    exact ⟨x, Or.inl mx, dom_pair hd (by rw [xh, xd]; linarith) (by rw [xh]; linarith)
      (by rw [xd]; linarith)⟩

set_option maxHeartbeats 2000000 in
theorem b2T (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (Low : Set (Fin 5 → ℝ)) (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (zK : z ∉ W v h a b c d ∪ Low) (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q)
    (lz : Lev v h (z h))
    (uns0 : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        z h - lv v h + (z h + z (P a b c i) - v {h, P a b c i}) <
          ex v h a b c j + ex v h a b c l - De v h a b) :
    ∃ x ∈ W v h a b c d ∪ Low, VNM.Dominates v x z := by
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
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z (P a b c 0) + z (P a b c 1) + z (P a b c 2) + z d = 1 := by
    rw [← sum_partners n z, hz.1, H.univ]
  have L := lv_le h _ lz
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
  have uns : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      k0 + sig i < ex v h a b c j + ex v h a b c l - De v h a b := by
    obtain ⟨i, j, l, p, q, r, s⟩ := uns0
    exact ⟨i, j, l, p, q, r, by rw [hk0, sige]; exact s⟩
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
      ∃ x ∈ W v h a b c d ∪ Low, VNM.Dominates v x z := by
    intro eta s eta0 eta1 two tot g1 g2 g3
    have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * (k0 + eta) + s t := by
      intro t
      have : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
      rcases this i1 i2 i3 t i12 i13 i23 with q | q | q <;> rw [q]
      · linarith [zsi i1]
      · linarith [zsi i2]
      · linarith [exD i3]
    obtain ⟨x, mx, xh, -, xp⟩ := mk H T (k0 + eta) s (by linarith) (by linarith) two tot rho
    refine ⟨x, Or.inl mx, dom_T H T i13.symm i23.symm i12 tot xh xp g3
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

/-! ## The tail type -/

namespace TL

/-- The bad triples of `h` form a triangle `abc` with the pendant `hcd`. -/
structure TailT (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bab : 0 < Ex v h {h, a, b}
  bac : 0 < Ex v h {h, a, c}
  bbc : 0 < Ex v h {h, b, c}
  bcd : 0 < Ex v h {h, c, d}
  le1 : Ex v h {h, a, c} ≤ Ex v h {h, a, b}
  le2 : Ex v h {h, b, c} ≤ Ex v h {h, a, c}
  lecd : Ex v h {h, c, d} ≤ Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U →
    U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, c} ∨ U = {h, c, d}

/-- The game with `v(hcd)` lowered until `hcd` has excess zero. -/
noncomputable def cut (v : Finset (Fin 5) → ℝ) (h c d : Fin 5) : Finset (Fin 5) → ℝ :=
  fun S => if S = {h, c, d} then v {h, c} + v {h, d} - lv v h else v S

section
variable {h a b c d : Fin 5}

theorem cut_ne {S : Finset (Fin 5)} (q : S ≠ {h, c, d}) : cut v h c d S = v S := if_neg q

theorem ex_cd (n : [h, c, d].Nodup) :
    Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
  unfold Ex; rw [X_triple h c d n]

theorem card_cd (n : [h, a, b, c, d].Nodup) : ({h, c, d} : Finset (Fin 5)).card = 3 := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n
  exact Finset.card_eq_three.2 ⟨h, c, d, hc, hd, cd, rfl⟩

theorem cut_card (n : [h, a, b, c, d].Nodup) {S : Finset (Fin 5)} (q : S.card ≠ 3) :
    cut v h c d S = v S := cut_ne (fun e => q (e ▸ card_cd n))

theorem cut_pair (n : [h, a, b, c, d].Nodup) {p q : Fin 5} (pq : p ≠ q) :
    cut v h c d {p, q} = v {p, q} := cut_card n (by rw [Finset.card_pair pq]; decide)

/-- `hst` other than `hcd`: `s` or `t` lies in `{a, b}`. -/
theorem cut_tri (n : [h, a, b, c, d].Nodup) {s : Fin 5} (sh : s ≠ h) (sc : s ≠ c) (sd : s ≠ d)
    {S : Finset (Fin 5)} (m : s ∈ S) : cut v h c d S = v S := by
  refine cut_ne (fun e => ?_)
  rw [e] at m
  simp [sh, sc, sd] at m

theorem cut_le (T : TailT v h a b c d) (S : Finset (Fin 5)) : cut v h c d S ≤ v S := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n0
  by_cases q : S = {h, c, d}
  · rw [q, cut, if_pos rfl]
    have := T.bcd
    rw [ex_cd (by simp [hc, hd, cd])] at this
    linarith
  · rw [cut_ne q]

structure TNums (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  D : Ex v h {h, a, b} = 3 * (lv v h - fv v h)
  g2 : 2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1
  g0 : 0 ≤ lv v h

theorem tnums (H : Game v) (T : TailT v h a b c d) : TNums v h a b c d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have D := worst_excess h _ (tri_mem h a b nab) (fun U hU => by
    by_cases q : 0 < Ex v h U
    · rcases T.only U hU q with r | r | r | r
      · rw [r]
      · rw [r]; exact T.le1
      · rw [r]; exact T.le2.trans T.le1
      · rw [r]; exact T.lecd
    · exact le_trans (not_lt.1 q) T.bab.le) T.bab
  have f := three_f (v := v) n
  have N := zn H n
  have Eab := N.Eab
  refine ⟨D, by rw [Eab] at D; linarith, N.g0⟩

theorem cut_game (H : Game v) (T : TailT v h a b c d) : Game (cut v h c d) := by
  have n := T.nodup
  have N := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have c3 := card_cd n
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  refine
    { univ := by rw [cut_card n (by simp)]; exact H.univ
      single := fun i => by rw [cut_card n (by simp)]; exact H.single i
      two := fun S q => by rw [cut_card n (by omega)]; exact H.two S q
      three := fun S q => ?_
      four := fun S q => by rw [cut_card n (by omega)]; exact H.four S q
      empty := by rw [cut_card n (by simp)]; exact H.empty }
  by_cases e : S = {h, c, d}
  · have t := (t_bounds H nab).2
    have hi := (H.three _ c3).2
    have g2 := N.g2
    have g0 := N.g0
    have r := T.bcd
    rw [ex_cd ncd] at r
    rw [e, cut, if_pos rfl]
    constructor <;> linarith
  · rw [cut_ne e]; exact H.three S q

theorem cut_lv (H : Game v) (T : TailT v h a b c d) : lv (cut v h c d) h = lv v h := by
  have n := T.nodup
  have N := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have pr : ∀ j ∈ Finset.univ.erase h, cut v h c d {h, j} = v {h, j} := fun j hj =>
    cut_pair n (Finset.ne_of_mem_erase hj).symm
  have sum : ∑ j ∈ Finset.univ.erase h, cut v h c d {h, j}
      = ∑ j ∈ Finset.univ.erase h, v {h, j} := Finset.sum_congr rfl pr
  apply le_antisymm
  · refine lv_le h _ ⟨by rw [sum]; exact (lev_lv h).1, fun x y hx hy xy => ?_⟩
    rw [cut_pair n hx.symm, cut_pair n hy.symm]
    have l := (lev_lv (v := v) h).2 x y hx hy xy
    have := cut_le T (Finset.univ \ {x, y})
    linarith
  · have l := (lev_lv (v := cut v h c d) h).2 c d (Ne.symm hc) (Ne.symm hd) cd
    have e : (Finset.univ \ {c, d} : Finset (Fin 5)) = {h, a, b} := by
      have u := univ5 n
      rw [u]
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨r | r | r | r | r, q⟩
        · exact Or.inl r
        · exact Or.inr (Or.inl r)
        · exact Or.inr (Or.inr r)
        · exact absurd (Or.inl r) q
        · exact absurd (Or.inr r) q
      · rintro (r | r | r) <;> subst r
        · exact ⟨Or.inl rfl, by simp [hc, hd]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [ac, ad]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [bc, bd]⟩
    rw [e, cut_pair n hc, cut_pair n hd, cut_tri n (Ne.symm ha) ac ad (by simp)] at l
    have g2 := N.g2
    linarith

theorem cut_ex (H : Game v) (T : TailT v h a b c d) {U : Finset (Fin 5)} (q : U ≠ {h, c, d}) :
    Ex (cut v h c d) h U = Ex v h U := by
  have n := T.nodup
  unfold Ex X
  rw [cut_lv H T, cut_ne q]
  congr 2
  exact Finset.sum_congr rfl fun j hj => cut_pair n (Finset.ne_of_mem_erase hj).symm

theorem cut_ex_cd (H : Game v) (T : TailT v h a b c d) : Ex (cut v h c d) h {h, c, d} = 0 := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, hc, hd⟩, -, -, cd⟩ := n0
  rw [ex_cd (by simp [hc, hd, cd]), cut_lv H T, cut_pair n hc, cut_pair n hd, cut, if_pos rfl]
  ring

/-- `hab`, `hac`, `hbc` keep their excess. -/
theorem cut_exs (H : Game v) (T : TailT v h a b c d) :
    Ex (cut v h c d) h {h, a, b} = Ex v h {h, a, b} ∧
      Ex (cut v h c d) h {h, a, c} = Ex v h {h, a, c} ∧
      Ex (cut v h c d) h {h, b, c} = Ex v h {h, b, c} := by
  have n := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  have ne : ∀ (S : Finset (Fin 5)) (s : Fin 5), s ∈ S → s ≠ h → s ≠ c → s ≠ d → S ≠ {h, c, d} := by
    intro S s m x y z e
    rw [e] at m
    simp [x, y, z] at m
  exact ⟨cut_ex H T (ne _ a (by simp) (Ne.symm ha) ac ad), cut_ex H T (ne _ a (by simp) (Ne.symm ha) ac ad),
    cut_ex H T (ne _ b (by simp) (Ne.symm hb) bc bd)⟩

theorem cut_three (H : Game v) (T : TailT v h a b c d) : ThreeBad (cut v h c d) h a b c d := by
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  refine ⟨T.nodup, e1 ▸ T.bab, e2 ▸ T.bac, e3 ▸ T.bbc, by rw [e1, e2]; exact T.le1,
    by rw [e2, e3]; exact T.le2, fun U hU q => ?_⟩
  have ncd : U ≠ {h, c, d} := fun e => by
    rw [e, cut_ex_cd H T] at q; exact lt_irrefl _ q
  rw [cut_ex H T ncd] at q
  rcases T.only U hU q with r | r | r | r
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr r)
  · exact absurd r ncd

theorem cut_imp (T : TailT v h a b c d) :
    VNM.imputations (cut v h c d) = VNM.imputations v := by
  have n := T.nodup
  have e1 : cut v h c d Finset.univ = v Finset.univ := cut_card n (by simp)
  have e2 : ∀ i, cut v h c d {i} = v {i} := fun i => cut_card n (by simp)
  ext x
  simp only [VNM.imputations, Set.mem_setOf_eq, e1, e2]

theorem cut_dom (T : TailT v h a b c d) {x z : Fin 5 → ℝ}
    (q : VNM.Dominates (cut v h c d) x z) : VNM.Dominates v x z := by
  obtain ⟨S, ne, le, gt⟩ := q
  exact ⟨S, ne, le.trans (cut_le T S), gt⟩

theorem cut_W (H : Game v) (T : TailT v h a b c d) :
    W3.W (cut v h c d) h a b c d = W3.W v h a b c d := by
  have n := T.nodup
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  have ex : W3.ex (cut v h c d) h a b c = W3.ex v h a b c := by unfold W3.ex; rw [e1, e2, e3]
  have De : W3.De (cut v h c d) h a b = W3.De v h a b := e1
  have EE : W3.EE (cut v h c d) h a b c = W3.EE v h a b c := by unfold W3.EE; rw [e1, e2, e3]
  have hp : ∀ i, h ≠ W3.P a b c i := (W3.partners n).1
  unfold W3.W
  rw [cut_imp T, ex, De, EE, e2, cut_lv H T, cut_pair n hd]
  simp only [cut_pair n (hp _)]

theorem cut_Low (H : Game v) (T : TailT v h a b c d) :
    N3.Low (cut v h c d) h a b c d = N3.Low v h a b c d := by
  have n := T.nodup
  obtain ⟨e1, e2, e3⟩ := cut_exs H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, -⟩ := n0
  have EE : W3.EE (cut v h c d) h a b c = W3.EE v h a b c := by unfold W3.EE; rw [e1, e2, e3]
  unfold N3.Low
  rw [cut_imp T, EE, e1, e2, e3, cut_lv H T, cut_pair n ha, cut_pair n hb, cut_pair n hc,
    cut_pair n hd]

theorem cut_arm (T : TailT v h a b c d) {t : ℝ} (q : Arm v h t) : Arm (cut v h c d) h t := by
  intro u uh
  rw [cut_pair T.nodup (Ne.symm uh), cut_card T.nodup (by simp)]
  exact q u uh

theorem zdata (H : Game v) (T : TailT v h a b c d)
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c}) :
    ZData v h a b c d := by
  have n := T.nodup
  have N := zn H n
  have Nt := tnums H T
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := Nt.D
  have good : ∀ s t : Fin 5, [h, s, t].Nodup → ({h, s, t} : Finset (Fin 5)) ≠ {h, a, b} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, a, c} → ({h, s, t} : Finset (Fin 5)) ≠ {h, b, c} →
      ({h, s, t} : Finset (Fin 5)) ≠ {h, c, d} → Ex v h {h, s, t} ≤ 0 :=
    fun s t m n1 n2 n3 n4 => by
      by_contra q
      rcases T.only _ (tri_mem h s t m) (not_le.1 q) with r | r | r | r
      exacts [n1 r, n2 r, n3 r, n4 r]
  have gad : Ex v h {h, a, d} ≤ 0 := good a d (by simp [ha, hd, ad])
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm cd]))
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm bd, Ne.symm cd]))
    (tri_ne_of_mem (x := a) (by simp) (by simp [Ne.symm ha, ac, ad]))
  have gbd : Ex v h {h, b, d} ≤ 0 := good b d (by simp [hb, hd, bd])
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]))
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm cd]))
    (tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm bd, Ne.symm cd]))
    (tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]))
  have S : ∀ s p q r : Fin 5, [h, s, p, q, r].Nodup → Pn v h s ≤ v {h, s} →
      v {h, s, p} + v {h, s, q} + v {h, s, r} - 1 ≤ 2 * v {h, s} := by
    intro s p q r m h5
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨-, -, ⟨pq, pr⟩, qr⟩ := m0
    unfold Pn at h5
    rw [univ_pair m, sum3 (fun j => v {h, s, j}) p q r (by simp [pq, pr, qr])] at h5
    linarith
  have Sa := S a b c d n h5a
  have Sb := S b a c d (by
    simp [ha, hb, hc, hd, Ne.symm ab, cd, ac, ad, bc, bd]) h5b
  have Sc := S c a b d (by
    simp [ha, hb, hc, hd, Ne.symm ac, Ne.symm bc, cd, ab, ad, bd]) h5c
  have e1 : v {h, c, a} = v {h, a, c} := by rw [Finset.pair_comm]
  have e2 : v {h, c, b} = v {h, b, c} := by rw [Finset.pair_comm]
  have e3 : v {h, b, a} = v {h, a, b} := by rw [Finset.pair_comm]
  have f := N.f
  have Eab := N.Eab
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  have Ecd := N.Ecd
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have bac := T.bac
  have bbc := T.bbc
  refine ⟨n, D, T.bcd, lecd, le1, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 4000000 in
/-- (L), (B1), (B2), (B3) for a player of tail type with `W`, the lower pieces of type N and `Z`. -/
theorem props_tail (H : Game v) (T : TailT v h a b c d) (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c}) :
    Props v h (W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata H T h5a h5b h5c
  have D := Z.D
  have H' := cut_game H T
  have T' := cut_three H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have EE' : W3.EE (cut v h c d) h a b c = W3.EE v h a b c := by
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    unfold W3.EE; rw [e1, e2, e3]
  have EEneg : W3.EE v h a b c < 0 := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := Z.sc
    have := Z.r0
    linarith
  have lev' : ∀ t, Lev v h t → Lev (cut v h c d) h t := fun t l =>
    (lev_lv (v := cut v h c d) h).mono (lv'.symm ▸ lv_le h _ l)
  -- the dominators found in the lowered game
  have back : ∀ z : Fin 5 → ℝ, (∃ x ∈ W3.W (cut v h c d) h a b c d ∪
        N3.Low (cut v h c d) h a b c d, VNM.Dominates (cut v h c d) x z) →
      ∃ x ∈ (W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
        VNM.Dominates v x z := by
    rintro z ⟨x, xm, q⟩
    rw [cut_W H T, cut_Low H T] at xm
    exact ⟨x, Or.inl (Or.inl xm), cut_dom T q⟩
  have zfin : ∀ (z x : Fin 5 → ℝ), x ∈ ZK v h a b c d → VNM.Dominates v x z →
      ∃ x ∈ (W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
        VNM.Dominates v x z := fun z x xm q => ⟨x, Or.inl (Or.inr xm), q⟩
  refine ⟨fun z hz zK _ nl => ?_, ?_, ?_, ?_⟩
  · -- (L)
    refine back z (N3.lowerT H' T' (by rw [EE']; exact EEneg) _ Set.subset_union_right z
      (imp'.symm ▸ hz) (fun m => zK (Or.inl (Or.inr (cut_Low H T ▸ m))))
      (fun l => nl ?_))
    exact (lev_lv h).mono (lv' ▸ lv_le h _ l)
  · -- (B1)
    intro j jh z hz zK _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    have pj : cut v h c d {h, j} = v {h, j} := cut_pair n (Ne.symm jh)
    by_cases tri : (j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ z h) ∧
        (j = b → lv v h + Ex v h {h, b, c} ≤ z h) ∧
        (j = c → lv v h + W3.EE v h a b c ≤ z h)
    swap
    · refine back z (W3.b1T H' T' _ j jh z (imp'.symm ▸ hz) (by rw [pj]; exact zj) (lev' _ lz) ?_)
      obtain ⟨-, e2, e3⟩ := cut_exs H T
      rw [lv', EE', e2, e3]
      exact tri
    obtain ⟨ca, cb, -⟩ := tri
    have thr : lv v h + Ex v h {h, c, d} ≤ z h → Thr v h j (z h) := by
      intro big
      refine ⟨lz, h1.mono L, fun U U' cU mU cU' mU' cp => ?_⟩
      have mem : ∀ V : Finset (Fin 5), V.card = 3 → h ∈ V → V ∈ tri h := fun V x y => by
        simp only [_root_.VNM.Tops.tri, Finset.mem_filter, Finset.mem_powersetCard]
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
      have fin : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) →
          X v h U + X v h U' + 3 * fv v h ≤ z h := fun q => by
        unfold Ex at q D
        linarith
      apply fin
      have le1 := T.le1
      have le2 := T.le2
      have lecd := T.lecd
      have bcd := T.bcd
      have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
      have symm : ∀ x y : Finset (Fin 5), Couple h j x y → Couple h j y x := by
        rintro x y ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · exact ⟨ne.symm, Or.inl c'.symm⟩
        · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
        · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
      have C1 : Couple h j {h, a, b} {h, a, c} →
          Ex v h {h, a, b} + Ex v h {h, a, c} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        rintro ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have x1 : a ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          have x2 : a ∈ ({h, a, c} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          exact absurd x2 (Finset.disjoint_left.1 c' x1)
        · have : j = a := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at m1 m2
            rcases m1 with r | r
            · exact r
            rcases m2 with r' | r'
            · exact r'
            exact absurd (r.symm.trans r') bc
          linarith [ca (Or.inl this)]
        · have : j = d := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or, not_or] at m1 m2
            rcases m' with r | r | r | r
            · exact absurd r m1.1
            · exact absurd r m1.2
            · exact absurd r m2.2
            · exact r
          linarith [ca (Or.inr this)]
      have C2 : Couple h j {h, a, b} {h, b, c} →
          Ex v h {h, a, b} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        rintro ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have x1 : b ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          have x2 : b ∈ ({h, b, c} : Finset (Fin 5)).erase h := by simp [Ne.symm hb]
          exact absurd x2 (Finset.disjoint_left.1 c' x1)
        · have : j = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at m1 m2
            rcases m1 with r | r
            · rcases m2 with r' | r'
              · exact r'
              exact absurd (r.symm.trans r') ac
            · exact r
          linarith [cb this]
        · have : j = d := by
            simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or, not_or] at m1 m2
            rcases m' with r | r | r | r
            · exact absurd r m1.1
            · exact absurd r m1.2
            · exact absurd r m2.2
            · exact r
          linarith [ca (Or.inr this)]
      have C3 : Ex v h {h, a, c} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h) := by
        linarith
      rcases T.only U (mem U cU mU) bU with r | r | r | r <;>
        rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' | r' <;>
        rw [r, r'] at cp ⊢
      all_goals first
        | exact absurd rfl cp.1
        | exact C1 cp
        | exact C2 cp
        | exact C3
        | (rw [add_comm]; exact C1 (symm _ _ cp))
        | (rw [add_comm]; exact C2 (symm _ _ cp))
        | (rw [add_comm]; exact C3)
        | linarith
    have zr : z h < lv v h + Ex v h {h, c, d} := not_le.1 fun q => nt (thr q)
    have bcd := T.bcd
    have zj0 := z0 j
    have fin : ∀ (y : ℝ) (x : Fin 5 → ℝ), x ∈ ZK v h a b c d → x h = y → x j = v {h, j} - y →
        z h < y → y < v {h, j} - z j →
        ∃ x ∈ (W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d) ∪ VNM.core v,
          VNM.Dominates v x z := by
      intro y x xm xh xj y1 y4
      refine zfin z x xm (dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_)
      all_goals linarith
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min zr (show z h < v {h, j} - z j by linarith))
    have y3 := y2.trans_le (min_le_left _ _)
    have y4 := y2.trans_le (min_le_right _ _)
    have sa := Z.sa
    have sb := Z.sb
    have sc := Z.sc
    have X1 := Z.X1
    have bac := T.bac
    have bbc := T.bbc
    have le1 := T.le1
    have le2 := T.le2
    rcases m' with r | r | r | r
    · have big := ca (Or.inl r)
      obtain ⟨x, xm, e1, e2, -⟩ := mem_Z H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
        (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := cb r
      obtain ⟨x, xm, e1, -, e3, -⟩ := mem_Z H Z (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
        (y - lv v h + Ex v h {h, b, c}) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · obtain ⟨mx, hmx⟩ : ∃ w, w = max 0 (y - lv v h + Ex v h {h, a, c}) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ le_max_left _ _
      have mx1 : y - lv v h + Ex v h {h, a, c} ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, b, c} := by
        rw [hmx]; exact max_le (by linarith) (by linarith)
      have mx3 : mx ≤ Ex v h {h, a, b} + (y - lv v h) := by linarith
      have Ead := Z.adD
      obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_Z H Z (y - lv v h) mx 0
        (by linarith) (by linarith) mx0 mx3 le_rfl (by linarith)
        (by linarith) (by
          have : Ex v h {h, a, d} ≤ 0 := by linarith
          linarith) (by linarith) (by
          have : Ex v h {h, b, d} ≤ 0 := by linarith
          linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
    · have big := ca (Or.inr r)
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z H Z (y - lv v h) (y - lv v h) (2 * (y - lv v h))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin y x xm (by linarith) (by rw [r]; linarith) y1 y4
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have L := lv_le h _ (lz h)
    have P2' : ∀ p q : Fin 5, p ≠ q → cut v h c d {p, q} ≤ z p + z q := fun p q pq => by
      rw [cut_pair n pq]; exact P2 p q pq
    have exv : W3.ex (cut v h c d) h a b c = W3.ex v h a b c := by
      obtain ⟨e1, e2, e3⟩ := cut_exs H T
      unfold W3.ex; rw [e1, e2, e3]
    have Dev : W3.De (cut v h c d) h a b = Ex v h {h, a, b} := (cut_exs H T).1
    have pp : ∀ i, cut v h c d {h, W3.P a b c i} = v {h, W3.P a b c i} := fun i =>
      cut_pair n ((W3.partners n).1 i)
    by_cases uns : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        z h - lv v h + (z h + z (W3.P a b c i) - v {h, W3.P a b c i}) <
          W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b}
    · refine back z (W3.b2T H' T' _ z (imp'.symm ▸ hz)
        (fun m => zK (Or.inl (by rwa [cut_W H T, cut_Low H T] at m))) P2' (lev' _ (lz h)) ?_)
      rw [lv', exv, Dev]
      simpa only [pp] using uns
    have safe3 : ∀ (i j l : Fin 3), i ≠ j → i ≠ l → j ≠ l →
        W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b} ≤
          z h - lv v h + (z h + z (W3.P a b c i) - v {h, W3.P a b c i}) :=
      fun i j l p q r => not_lt.1 fun s => uns ⟨i, j, l, p, q, r, s⟩
    have s0 : ∀ j, h ≠ j → 0 ≤ z h + z j - v {h, j} := fun j hj => by
      have := P2 h j hj; linarith
    have sa0 := s0 a ha
    have sb0 := s0 b hb
    have Ead : Ex v h {h, a, d} ≤ 0 := by
      have := Z.sa; have := T.bac; linarith
    have Ebd : Ex v h {h, b, d} ≤ 0 := by
      have := Z.sb; have := T.bbc; linarith
    by_cases zr : z h < lv v h + Ex v h {h, c, d}
    · have lac : Ex v h {h, a, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
          z h - lv v h + (z h + z a - v {h, a}) :=
        safe3 0 1 2 (by decide) (by decide) (by decide)
      have lbc : Ex v h {h, b, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
          z h - lv v h + (z h + z b - v {h, b}) :=
        safe3 1 0 2 (by decide) (by decide) (by decide)
      obtain ⟨x, xm, xd⟩ := Z_upper H Z z hz (fun q => zK (Or.inr q)) L zr (P2 h a ha)
        (P2 h b hb) (P2 h c hc) (P2 h d hd) (by linarith) (by linarith) (by linarith)
        (by linarith)
      exact zfin z x xm xd
    exfalso
    apply ns
    have big := not_lt.1 zr
    have D3 : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := D
    -- the couples of bad triples
    have two : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' →
        Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) ∨
        ∃ p, p ≠ h ∧ p ∈ U ∧ p ∈ U' ∧
          Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) + (z h + z p - v {h, p}) := by
      intro U m U' m' ne
      have le1 := T.le1
      have le2 := T.le2
      have lecd := T.lecd
      have bab := T.bab
      have max : ∀ V ∈ tri h, Ex v h V ≤ Ex v h {h, a, b} := fun V mV => by
        by_cases q : 0 < Ex v h V
        · rcases T.only V mV q with r | r | r | r <;> rw [r]
          · exact le1
          · exact le2.trans le1
          · exact lecd
        · linarith [not_lt.1 q]
      have a1 := max U m
      have a2 := max U' m'
      by_cases bU : 0 < Ex v h U
      swap
      · exact Or.inl (by linarith [not_lt.1 bU])
      by_cases bU' : 0 < Ex v h U'
      swap
      · exact Or.inl (by linarith [not_lt.1 bU'])
      have c1 : Ex v h {h, a, b} + Ex v h {h, a, c} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z a - v {h, a}) := by
        have : Ex v h {h, a, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
            z h - lv v h + (z h + z a - v {h, a}) :=
          safe3 0 1 2 (by decide) (by decide) (by decide)
        linarith
      have c2 : Ex v h {h, a, b} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z b - v {h, b}) := by
        have : Ex v h {h, b, c} + Ex v h {h, a, b} - Ex v h {h, a, b} ≤
            z h - lv v h + (z h + z b - v {h, b}) :=
          safe3 1 0 2 (by decide) (by decide) (by decide)
        linarith
      have c3 : Ex v h {h, a, c} + Ex v h {h, b, c} ≤ Ex v h {h, a, b} + (z h - lv v h)
          + (z h + z c - v {h, c}) := by
        have : Ex v h {h, b, c} + Ex v h {h, a, c} - Ex v h {h, a, b} ≤
            z h - lv v h + (z h + z c - v {h, c}) :=
          safe3 2 0 1 (by decide) (by decide) (by decide)
        linarith
      rcases T.only U m bU with r | r | r | r <;> rcases T.only U' m' bU' with r' | r' | r' | r'
      all_goals first
        | exact absurd (r.trans r'.symm) ne
        | exact Or.inl (by rw [r, r']; linarith)
        | (refine Or.inr ⟨a, Ne.symm ha, ?_, ?_, ?_⟩
           · rw [r]; simp
           · rw [r']; simp
           · rw [r, r']; linarith)
        | (refine Or.inr ⟨b, Ne.symm hb, ?_, ?_, ?_⟩
           · rw [r]; simp
           · rw [r']; simp
           · rw [r, r']; linarith)
        | (refine Or.inr ⟨c, Ne.symm hc, ?_, ?_, ?_⟩
           · rw [r]; simp
           · rw [r']; simp
           · rw [r, r']; linarith)
    have disj : ∀ j k x o : Fin 5, [h, j, k].Nodup → [h, x, o].Nodup → j ≠ x → j ≠ o →
        k ≠ x → k ≠ o → Ex v h {h, j, k} + Ex v h {h, x, o}
          ≤ 3 * (lv v h - fv v h) + (z h - lv v h) := by
      intro j k x o m1 m2 jx jo kx ko
      have m10 := m1
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m10
      obtain ⟨⟨hj, hk⟩, jk⟩ := m10
      have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} :=
        tri_ne_of_mem (x := j) (by simp) (by simp [Ne.symm hj, jx, jo])
      rcases two _ (tri_mem h j k m1) _ (tri_mem h x o m2) ne with r | ⟨p, ph, p1, p2, -⟩
      · linarith
      simp only [Finset.mem_insert, Finset.mem_singleton, ph, false_or] at p1 p2
      rcases p1 with r1 | r1 <;> rcases p2 with r2 | r2
      · exact absurd (r1.symm.trans r2) jx
      · exact absurd (r1.symm.trans r2) jo
      · exact absurd (r1.symm.trans r2) kx
      · exact absurd (r1.symm.trans r2) ko
    refine safe_of_excess h1 z (lz h) S Sc hS (fun j k x o nn _ => ?_)
      (fun j k x o nn _ => ?_) (fun j k x o nn _ => ?_)
    all_goals
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at nn
      obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn
    · exact disj j k x o (by simp [hj, hk, jk]) (by simp [hx, ho, xo]) jx jo kx ko
    · have P := P2 h j hj
      have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} :=
        tri_ne_of_mem (x := k) (by simp) (by simp [Ne.symm hk, Ne.symm jk, ko])
      rcases two _ (tri_mem h j k (by simp [hj, hk, jk])) _ (tri_mem h j o (by simp [hj, ho, jo]))
        ne with r | ⟨p, ph, p1, p2, r⟩
      · linarith
      have pj : p = j := by
        simp only [Finset.mem_insert, Finset.mem_singleton, ph, false_or] at p1 p2
        rcases p1 with r1 | r1
        · exact r1
        rcases p2 with r2 | r2
        · exact r2
        exact absurd (r1.symm.trans r2) ko
      rw [pj] at r
      linarith
    · exact disj j x k o (by simp [hj, hx, jx]) (by simp [hk, ho, ko]) jk jo (Ne.symm kx) xo
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ q
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at q
    linarith

end

/-! ### Witness -/

/-- In hundredths: pairs 30, triple `012` 55, `013`, `023` and `034` 53, the others 45,
four-sets 70. -/
def tn (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then (if S = {0, 1, 2} then 55
    else if S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {0, 3, 4} then 53 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def tv (S : Finset (Fin 5)) : ℝ := (tn S : ℝ) / 100

theorem tn_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → tn S = 0) ∧ (S.card = 2 → tn S = 30) ∧
    (S.card = 3 → 45 ≤ tn S ∧ tn S ≤ 55) ∧ (S.card = 4 → tn S = 70) := by decide

theorem tn_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, tn {p, q, j} ≤ 100 + 2 * tn {p, q} := by decide

theorem t_val (S : Finset (Fin 5)) (k : ℕ) (h : tn S = k) : tv S = k / 100 := by
  unfold tv; rw [h]

theorem t_game : Game tv where
  univ := by rw [t_val _ 100 (by decide)]; norm_num
  single i := by rw [t_val _ 0 ((tn_bounds _).1 rfl)]; norm_num
  two S h := by rw [t_val _ 30 ((tn_bounds S).2.1 h)]; norm_num
  three S h := by
    have q := (tn_bounds S).2.2.1 h
    unfold tv
    have a : (45:ℝ) ≤ tn S := by exact_mod_cast q.1
    have b : (tn S : ℝ) ≤ 55 := by exact_mod_cast q.2
    constructor <;> linarith
  four S h := by rw [t_val _ 70 ((tn_bounds S).2.2.2 h)]; norm_num
  empty := by rw [t_val _ 0 (by decide)]; norm_num

/-- The hypotheses can hold: player `0` is of tail type, and `props_tail` applies to it. -/
theorem witnessTail : Game tv ∧ H5 tv ∧ TailT tv 0 1 2 3 4 ∧
    ∃ Kh : Set (Fin 5 → ℝ), Props tv 0 Kh := by
  have h5 : H5 tv := by
    intro p q h
    have : ((∑ j ∈ Finset.univ \ {p, q}, tn {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * tn {p, q} := by
      exact_mod_cast tn_h5 p q h
    rw [Nat.cast_sum] at this
    unfold Pn tv
    rw [← Finset.sum_div]
    linarith
  have two : ∀ p q : Fin 5, p ≠ q → tv {p, q} = 30/100 := fun p q h =>
    t_val _ 30 ((tn_bounds _).2.1 (Finset.card_pair h))
  have rows : Lev tv 0 (3/40) := by
    refine ⟨?_, fun x y hx hy xy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
      have le := (t_game.three _ c).2
      rw [two 0 x hx.symm, two 0 y hy.symm]; linarith
  have l : lv tv 0 = 3/40 := by
    refine le_antisymm (lv_le 0 _ rows) ?_
    have := arm_le_lv (v := tv) (h := 0) (j := 1) (k := 2) (x := 3) (y := 4) (by decide)
    rw [two 0 3 (by decide), two 0 4 (by decide), t_val {0, 1, 2} 55 (by decide)] at this
    exact le_trans (by norm_num) this
  have exv : ∀ (x y : Fin 5) (k : ℕ), [(0:Fin 5), x, y].Nodup → tn {0, x, y} = k →
      Ex tv 0 {0, x, y} = (k:ℝ)/100 - 21/40 := by
    intro x y k nd e
    have nd0 := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nd0
    unfold Ex
    rw [X_triple _ _ _ nd, t_val _ k e, two 0 x nd0.1.1, two 0 y nd0.1.2, l]
    ring
  have e1 := exv 1 2 55 (by decide) (by decide)
  have e2 := exv 1 3 53 (by decide) (by decide)
  have e3 := exv 2 3 53 (by decide) (by decide)
  have e4 := exv 3 4 53 (by decide) (by decide)
  have bad : ∀ U : Finset (Fin 5), U.card = 3 → 0 ∈ U → tn U = 45 ∨
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = {0, 2, 3} ∨ U = {0, 3, 4} := by decide
  have XU : ∀ U ∈ tri 0, Ex tv 0 U = tv U - 60/100 + lv tv 0 := by
    intro U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    unfold Ex X
    rw [Finset.sum_congr rfl fun j hj => two 0 j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2]
    norm_num
  have T : TailT tv 0 1 2 3 4 := by
    refine ⟨by decide, by rw [e1]; norm_num, by rw [e2]; norm_num, by rw [e3]; norm_num,
      by rw [e4]; norm_num, by rw [e1, e2]; norm_num, le_of_eq (by rw [e2, e3]),
      by rw [e4, e1]; norm_num, fun U hU q => ?_⟩
    have hU' := hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU'
    rcases bad U hU'.1.2 hU'.2 with b | b
    · rw [XU U hU, t_val U 45 b, l] at q
      norm_num at q
    · exact b
  have arm : Arm tv 0 (lv tv 0) := by
    intro u hu
    have four : tv (Finset.univ.erase u) = 70/100 := by
      have : ∀ u : Fin 5, tn (Finset.univ.erase u) = 70 := by decide
      exact t_val _ 70 (this u)
    rw [four, two 0 u hu.symm, l]
    norm_num
  exact ⟨t_game, h5, T, _, props_tail t_game T arm (h5 0 1 (by decide)) (h5 0 2 (by decide))
    (h5 0 3 (by decide))⟩

end TL

end VNM.Tops

#print axioms VNM.Tops.TL.props_tail
#print axioms VNM.Tops.TL.witnessTail
