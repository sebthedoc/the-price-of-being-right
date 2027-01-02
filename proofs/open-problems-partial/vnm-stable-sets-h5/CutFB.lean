import CutFA
/-! `F1`-`F4` on the segment and `Zs` pieces, and assembled over `IsCut`. -/
open Finset
namespace VNM.Tops
variable {v : Finset (Fin 5) → ℝ}

theorem compl2 : ∀ h i k : Fin 5, [h, i, k].Nodup → ∃ m o : Fin 5, [h, i, k, m, o].Nodup := by decide
theorem compl3 : ∀ h i k m : Fin 5, [h, i, k, m].Nodup → ∃ o : Fin 5, [h, i, k, m, o].Nodup := by decide

theorem f14_seg (H : Game v) {h s : Fin 5} (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0)
    {x : Fin 5 → ℝ} (hx : x ∈ Seg' v h s) : F14 v h x := by
  obtain ⟨xi, xf, xe⟩ := hx
  have xh0 : 0 ≤ x h := by have := xi.2 h; rwa [H.single] at this
  have four : ∀ {p q r t : Fin 5}, [h, p, q, r, t].Nodup →
      3 * fv v h = v {h, p} + v {h, q} + v {h, r} + v {h, t} - 1 ∧
      x h + x p + x q + x r + x t = 1 := by
    intro p q r t n
    constructor
    · have e : ∑ j ∈ Finset.univ.erase h, v {h, j} = v {h, p} + v {h, q} + v {h, r} + v {h, t} := by
        have s1 := sum5 (fun j => v {h, j}) n
        have s2 := Finset.add_sum_erase Finset.univ (fun j => v {h, j}) (Finset.mem_univ h)
        linarith
      unfold fv; rw [e]; ring
    · exact (sum5 x n).symm.trans (xi.1.trans H.univ)
  have wb : ∀ j, j ≠ h → 7/25 ≤ v {h, j} ∧ v {h, j} ≤ 7/20 := fun j hj => w_bounds H (Ne.symm hj)
  have fhi : fv v h ≤ 2/15 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, i ≠ h := exists_ne h
    obtain ⟨k, hk⟩ : ∃ k : Fin 5, [h, i, k].Nodup := by
      have : ∀ h i : Fin 5, i ≠ h → ∃ k : Fin 5, [h, i, k].Nodup := by decide
      exact this h i hi
    obtain ⟨m, o, n⟩ := compl2 h i k hk
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨a, b, c, d⟩, _⟩ := n0
    have q := (four n).1
    linarith [(wb i (Ne.symm a)).2, (wb k (Ne.symm b)).2, (wb m (Ne.symm c)).2, (wb o (Ne.symm d)).2]
  have key : ∀ j, j ≠ h → v {h, j} - fv v h ≤ x j := by
    intro j hj
    by_cases js : j = s
    · subst js
      have hh : ∀ h j : Fin 5, j ≠ h → ∃ p q r : Fin 5, [h, j, p, q, r].Nodup := by decide
      obtain ⟨p, q, r, n⟩ := hh h j hj
      have n0 := n
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at n0
      obtain ⟨⟨_, a, b, c⟩, ⟨d, e, f⟩, _⟩ := n0
      have q4 := four n
      have e1 := xe p (Ne.symm a) (Ne.symm d)
      have e2 := xe q (Ne.symm b) (Ne.symm e)
      have e3 := xe r (Ne.symm c) (Ne.symm f)
      linarith [q4.1, q4.2]
    · rw [xe j hj js]
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · intro i hi
    linarith [key i hi, (wb i hi).1]
  · intro i k n
    obtain ⟨m, o, n5⟩ := compl2 h i k n
    have n0 := n5
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨a, b, c, d⟩, ⟨ik, _⟩, _⟩ := n0
    have q := (four n5).1
    linarith [(wb m (Ne.symm c)).2, (wb o (Ne.symm d)).2, (wb i (Ne.symm a)).1,
      (wb k (Ne.symm b)).1, (H.two _ (Finset.card_pair ik)).2, key i (Ne.symm a), key k (Ne.symm b)]
  · intro i k m n
    obtain ⟨o, n5⟩ := compl3 h i k m n
    have n0 := n5
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨a, b, c, d⟩, ⟨ik, im, _⟩, ⟨km, _⟩, _⟩ := n0
    have q := (four n5).1
    have t := t_bounds H (p := i) (q := k) (r := m) (by simp [ik, im, km])
    linarith [t.2, (wb o (Ne.symm d)).2, key i (Ne.symm a), key k (Ne.symm b), key m (Ne.symm c)]
  · intro i k n c
    exact absurd (g _ (tri_mem h i k n)) (not_le.2 c)

theorem f14_zs (H : Game v) {h : Fin 5} {x : Fin 5 → ℝ} (hx : x ∈ Zs v h) : F14 v h x := by
  unfold Zs at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨p, hp, xi, xl, xu, xp, xw, _⟩ := hx
  have c4 : (Finset.univ.erase p : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p)]; simp
  have f4 := (H.four _ c4).2
  have wp := (w_bounds H hp).2
  have xh : x h ≤ 7/100 := by linarith
  have xh0 : 0 ≤ x h := by have := xi.2 h; rwa [H.single] at this
  have key : ∀ j, j ≠ h → 21/100 ≤ x j := by
    intro j hj
    linarith [(w_bounds H (Ne.symm hj)).1, xw j (Ne.symm hj)]
  have strict : ∀ i k, [h, i, k].Nodup → v {i, k} < x i + x k := by
    intro i k n
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨a, b⟩, ik⟩ := n0
    linarith [(H.two _ (Finset.card_pair ik)).2, key i (Ne.symm a), key k (Ne.symm b)]
  refine ⟨by linarith, fun i hi => by linarith [key i hi], fun i k n => (strict i k n).le, ?_,
    fun i k n _ => strict i k n⟩
  intro i k m n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨a, b, c⟩, ⟨ik, im⟩, km⟩ := n0
  have t := t_bounds H (p := i) (q := k) (r := m) (by simp [ik, im, km])
  linarith [t.2, key i (Ne.symm a), key k (Ne.symm b), key m (Ne.symm c)]

/-- `F1`-`F4` of the table, and the bad pairs strictly, at every point of every cut set. -/
theorem f14 (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh Kc : Set (Fin 5 → ℝ)} (C : IsCut v h Kh Kc)
    {x : Fin 5 → ℝ} (hx : x ∈ Kc) : F14 v h x := by
  cases C with
  | none s hs g =>
    rcases hx with hx | hx
    exacts [f14_seg H hs g hx, f14_zs H hx]
  | one a b c d T =>
    rcases hx with hx | hx
    exacts [one_one_ArmA H h5 T hx, f14_zs H hx]
  | two a b c d T =>
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    exacts [one_two_PW H h5 T hx.1 hx.2, one_two_PS H h5 T hx, one_two_PZ H h5 T hx,
      one_two_PM H h5 T hx, one_two_PL H h5 T hx, f14_zs H hx]
  | k a b c d T =>
    rcases hx with hx | hx
    exacts [one_k_ArmA H h5 T hx, one_k_ZK H h5 T hx]
  | m a b c d T =>
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    exacts [one_m_PW H h5 T hx.1 hx.2, one_m_PS H h5 T hx, one_m_PZ H h5 T hx,
      one_m_PM H h5 T hx, one_m_PL H h5 T hx, one_m_ZK H h5 T hx]
  | d a b c d T hE =>
    rcases hx with (hx | hx) | hx
    exacts [one_d_W H h5 T hx.1 hx.2, one_d_D3 H h5 T hE hx, f14_zs H hx]
  | n a b c d T hE =>
    rcases hx with (hx | hx) | hx
    exacts [one_n_W H h5 T hx.1 hx.2, one_n_N3 H h5 T hE hx, f14_zs H hx]
  | p a b c d T =>
    rcases hx with hx | hx
    exacts [one_p_P3U H h5 T hx.1 hx.2, one_p_P3L H h5 T hx]
  | g a b c d T =>
    rcases hx with hx | hx
    exacts [one_g_GU H h5 T hx.1 hx.2, one_g_GL H h5 T hx]
  | tail a b c d T =>
    rcases hx with (hx | hx) | hx
    exacts [one_tail_W H h5 T hx.1 hx.2, one_tail_N3 H h5 T hx, one_tail_ZK H h5 T hx]
  | four a b c d T =>
    rcases hx with (hx | hx) | hx
    exacts [one_four_P3U H h5 T hx.1 hx.2, one_four_P3L H h5 T hx, one_four_ZK H h5 T hx]
  | fourG a b c d T =>
    rcases hx with (hx | hx) | hx
    exacts [one_fourG_U4 H h5 T hx.1 hx.2, one_fourG_GL H h5 T hx, one_fourG_ZK H h5 T hx]

end VNM.Tops

#print axioms VNM.Tops.f14
