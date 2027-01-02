import OneP
import J0

/-!
The cut sets of THEOREM-H5 (draft13, [J.1]) and one-player internal stability with them.
-/

set_option maxHeartbeats 400000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The cut of [J.1] for the player `h`: one pair for each joint couple of `h`
(partner `i`, fifth player `j`). -/
def Cut (v : Finset (Fin 5) → ℝ) (h : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | ∀ i j, CutP v h i j → v {i, j} ≤ x i + x j}

/-- `IsCut v h Kh Kc`: `Kh` is a list of pieces of `h` and `Kc` is the same list with the upper
pieces cut.  Upper: `W3.W`, `PW`, `P3.U`, `PG.Upp`, `FG.Upp4`.  Never cut: segment, arm, `Zs`,
`ZK`, and all lower tables (`PS PZ PM PL`, `D3.Low`, `N3.Low`, `P3.Low`, `PG.Low`). -/
inductive IsCut (v : Finset (Fin 5) → ℝ) (h : Fin 5) :
    Set (Fin 5 → ℝ) → Set (Fin 5 → ℝ) → Prop
  | none (s : Fin 5) (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0) :
      IsCut v h (Seg' v h s ∪ Zs v h) (Seg' v h s ∪ Zs v h)
  | one (a b c d : Fin 5) (T : TypeA v h a b c d) :
      IsCut v h (ArmA v h a b c d ∪ Zs v h) (ArmA v h a b c d ∪ Zs v h)
  | two (a b c d : Fin 5) (T : TwoBad v h a b c d) :
      IsCut v h (K2 v h a b c d ∪ Zs v h)
        ((PW v h a b c d ∩ Cut v h) ∪ PS v h a b c d ∪ PZ v h a b c d ∪ PM v h a b c d ∪
          PL v h a b c d ∪ Zs v h)
  | k (a b c d : Fin 5) (T : TypeK v h a b c d) : IsCut v h (KK v h a b c d) (KK v h a b c d)
  | m (a b c d : Fin 5) (T : TypeM v h a b c d) :
      IsCut v h (MK v h a b c d)
        ((PW v h a b c d ∩ Cut v h) ∪ PS v h a b c d ∪ PZ v h a b c d ∪ PM v h a b c d ∪
          PL v h a b c d ∪ ZK v h a b c d)
  | d (a b c d : Fin 5) (T : ThreeBad v h a b c d) (hE : 0 ≤ W3.EE v h a b c) :
      IsCut v h ((W3.W v h a b c d ∪ D3.Low v h a b c d) ∪ Zs v h)
        (((W3.W v h a b c d ∩ Cut v h) ∪ D3.Low v h a b c d) ∪ Zs v h)
  | n (a b c d : Fin 5) (T : ThreeBad v h a b c d) (hE : W3.EE v h a b c < 0) :
      IsCut v h ((W3.W v h a b c d ∪ N3.Low v h a b c d) ∪ Zs v h)
        (((W3.W v h a b c d ∩ Cut v h) ∪ N3.Low v h a b c d) ∪ Zs v h)
  | p (a b c d : Fin 5) (T : P3.BadP v h a b c d) :
      IsCut v h (P3.U v h a b c d ∪ P3.Low v h a b c d)
        ((P3.U v h a b c d ∩ Cut v h) ∪ P3.Low v h a b c d)
  | g (a b c d : Fin 5) (T : PG.BadG v h a b c d) :
      IsCut v h (PG.Upp v h a b c d ∪ PG.Low v h a b c d)
        ((PG.Upp v h a b c d ∩ Cut v h) ∪ PG.Low v h a b c d)
  | tail (a b c d : Fin 5) (T : TL.TailT v h a b c d) :
      IsCut v h (W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d)
        ((W3.W v h a b c d ∩ Cut v h) ∪ N3.Low v h a b c d ∪ ZK v h a b c d)
  | four (a b c d : Fin 5) (T : FL.FourT v h a b c d) :
      IsCut v h (P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d)
        ((P3.U v h a b c d ∩ Cut v h) ∪ P3.Low v h a b c d ∪ ZK v h a b c d)
  | fourG (a b c d : Fin 5) (T : FG.FourG v h a b c d) :
      IsCut v h (FG.Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d)
        ((FG.Upp4 v h a b c d ∩ Cut v h) ∪ PG.Low v h a b c d ∪ ZK v h a b c d)

theorem IsCut.isPieces {h : Fin 5} {Kh Kc : Set (Fin 5 → ℝ)} (C : IsCut v h Kh Kc) :
    IsPieces v h Kh := by
  cases C with
  | none s hs g => exact .none s hs g
  | one a b c d T => exact .one a b c d T
  | two a b c d T => exact .two a b c d T
  | k a b c d T => exact .k a b c d T
  | m a b c d T => exact .m a b c d T
  | d a b c d T hE => exact .d a b c d T hE
  | n a b c d T hE => exact .n a b c d T hE
  | p a b c d T => exact .p a b c d T
  | g a b c d T => exact .g a b c d T
  | tail a b c d T => exact .tail a b c d T
  | four a b c d T => exact .four a b c d T
  | fourG a b c d T => exact .fourG a b c d T

/-- Every list of pieces has its cut. -/
theorem IsCut.exists_of {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (P : IsPieces v h Kh) :
    ∃ Kc, IsCut v h Kh Kc := by
  cases P with
  | none s hs g => exact ⟨_, .none s hs g⟩
  | one a b c d T => exact ⟨_, .one a b c d T⟩
  | two a b c d T => exact ⟨_, .two a b c d T⟩
  | k a b c d T => exact ⟨_, .k a b c d T⟩
  | m a b c d T => exact ⟨_, .m a b c d T⟩
  | d a b c d T hE => exact ⟨_, .d a b c d T hE⟩
  | n a b c d T hE => exact ⟨_, .n a b c d T hE⟩
  | p a b c d T => exact ⟨_, .p a b c d T⟩
  | g a b c d T => exact ⟨_, .g a b c d T⟩
  | tail a b c d T => exact ⟨_, .tail a b c d T⟩
  | four a b c d T => exact ⟨_, .four a b c d T⟩
  | fourG a b c d T => exact ⟨_, .fourG a b c d T⟩

theorem IsCut.subset {h : Fin 5} {Kh Kc : Set (Fin 5 → ℝ)} (C : IsCut v h Kh Kc) : Kc ⊆ Kh := by
  have a : ∀ A : Set (Fin 5 → ℝ), A ∩ Cut v h ⊆ A := fun _ => Set.inter_subset_left
  cases C with
  | none s hs g => exact subset_rfl
  | one a b c d T => exact subset_rfl
  | k a b c d T => exact subset_rfl
  | two b c d e T =>
    unfold K2
    gcongr
    exact a _
  | m b c d e T =>
    unfold MK K2
    gcongr
    exact a _
  | d b c d e T hE =>
    gcongr
    exact a _
  | n b c d e T hE =>
    gcongr
    exact a _
  | p b c d e T =>
    gcongr
    exact a _
  | g b c d e T =>
    gcongr
    exact a _
  | tail b c d e T =>
    gcongr
    exact a _
  | four b c d e T =>
    gcongr
    exact a _
  | fourG b c d e T =>
    gcongr
    exact a _

/-- The cut pair is made of two partners. -/
theorem CutP.ne {h i j : Fin 5} (c : CutP v h i j) : i ≠ h ∧ j ≠ h ∧ i ≠ j := by
  obtain ⟨u, w, n, -⟩ := c
  have key : ∀ h i u w j : Fin 5, [h, i, u, w, j].Nodup → i ≠ h ∧ j ≠ h ∧ i ≠ j := by
    decide +kernel
  exact key _ _ _ _ _ n

/-- A joint couple of `h` with partner `i` is a joint couple of `i` with partner `h`: [J.1] asks
the two bad triples at both players, `CutP` states them at one, and `J0 > 0` gives the other. -/
theorem CutP.symm (H : Game v) {h i j : Fin 5} (c : CutP v h i j) : CutP v i h j := by
  obtain ⟨u, w, n, -, -, J⟩ := c
  have key : ∀ h i u w j : Fin 5, [h, i, u, w, j].Nodup →
      [i, h, u, w, j].Nodup ∧ [h, i, u, w, j].Nodup ∧
      (h ≠ u ∧ h ≠ w ∧ h ≠ j ∧ i ≠ u ∧ i ≠ w ∧ i ≠ j ∧ u ≠ w ∧ u ≠ j ∧ w ≠ j) ∧
      Finset.univ \ {u, j} = {h, i, w} ∧ Finset.univ \ {w, j} = {h, i, u} := by
    decide +kernel
  obtain ⟨n', -, ⟨hu, hw, hj, iu, iw, ij, uw, uj, wj⟩, e1, e2⟩ := key _ _ _ _ _ n
  have lev : ∀ p x y : Fin 5, x ≠ p → y ≠ p → x ≠ y →
      (v {p, x} + v {p, y} + v (Finset.univ \ {x, y}) - 1) / 2 ≤ lv v p := by
    intro p x y hx hy xy
    have := (lev_lv (v := v) p).2 x y hx hy xy
    exact this
  have A := lev h u j (Ne.symm hu) (Ne.symm hj) uj
  have B := lev h w j (Ne.symm hw) (Ne.symm hj) wj
  have C := lev i u j (Ne.symm iu) (Ne.symm ij) uj
  have D := lev i w j (Ne.symm iw) (Ne.symm ij) wj
  rw [e1] at A C
  rw [e2] at B D
  have L := lemma_J0 v H h i u w j n _ _ (lv v h) (lv v i) rfl rfl C D A B (by linarith)
  have eq : ∀ k : Fin 5, ({i, h, k} : Finset (Fin 5)) = {h, i, k} := fun k =>
    Finset.insert_comm i h {k}
  have hi : h ≠ i := fun r => by
    rw [r] at n
    simp at n
  have ex : ∀ k : Fin 5, i ≠ k → h ≠ k → 0 < v {h, i, k} - v {h, i} - v {i, k} + lv v i →
      0 < Ex v i {i, h, k} := by
    intro k ik hk r
    unfold Ex
    rw [X_triple i h k (by simp [hi.symm, ik, hk]), eq, Finset.pair_comm i h]
    exact r
  refine ⟨u, w, n', ex u iu hu L.1, ex w iw hw L.2.1, ?_⟩
  rw [eq, eq, Finset.pair_comm i h]
  linarith

/-- Every pair of partners is held by `x`. -/
def FullH (v : Finset (Fin 5) → ℝ) (h : Fin 5) (x : Fin 5 → ℝ) : Prop :=
  ∀ i j, i ≠ h → j ≠ h → i ≠ j → v {i, j} ≤ x i + x j

theorem fullW {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (q : v {a, b} ≤ x a + x b ∧ v {a, c} ≤ x a + x c ∧ v {a, d} ≤ x a + x d ∧
      v {b, c} ≤ x b + x c ∧ v {b, d} ≤ x b + x d ∧ v {c, d} ≤ x c + x d) : FullH v h x := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q
  exact all_pairs n (fun i j => v {i, j} ≤ x i + x j)
    (fun i j r => by rwa [Finset.pair_comm, add_comm]) q1 q2 q3 q4 q5 q6

theorem HeldS.full {h : Fin 5} {x : Fin 5 → ℝ} (s : HeldS v h x) : FullH v h x :=
  fun i j hi hj ij => (s i j hi hj ij).le

/-- An upper piece cut by `Cut` holds every pair: the uncut pairs by `HeldC`, the cut pairs by the
cut. -/
theorem full_of_cut (H : Game v) {h : Fin 5} {x : Fin 5 → ℝ} (c : HeldC v h x)
    (k : x ∈ Cut v h) : FullH v h x := by
  intro i j hi hj ij
  rcases c i j hi hj ij with r | r | r
  · exact r
  · exact k i j r
  · have := k j i r
    rw [Finset.pair_comm, add_comm]
    exact this

theorem zp_full (H : Game v) {h p : Fin 5} {x : Fin 5 → ℝ} (hp : h ≠ p)
    (hx : x ∈ Zp v h p) : FullH v h x := by
  obtain ⟨xi, p1, p2, p3, p4, p5⟩ := hx
  have key : ∀ h p : Fin 5, h ≠ p → ∃ i j k : Fin 5, [h, p, i, j, k].Nodup := by decide +kernel
  obtain ⟨i, j, k, n⟩ := key h p hp
  apply fullW n
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, hi, hj, hk⟩, -⟩ := n0
  have u1 := p4 i hi
  have u2 := p4 j hj
  have u3 := p4 k hk
  have f : v (Finset.univ.erase p) ≤ 18/25 :=
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩, ⟨w5, w6⟩, ⟨w7, w8⟩, ⟨w9, w10⟩, ⟨w11, w12⟩⟩ := pairs4 H n
  setup H n xi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Every point of a cut list holds every pair of partners. -/
theorem full_of_cutpieces (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh Kc : Set (Fin 5 → ℝ)}
    (C : IsCut v h Kh Kc) : ∀ y ∈ Kc, FullH v h y := by
  have C0 := heldC_of_pieces H h5 C.isPieces
  have sub := C.subset
  have up : ∀ A : Set (Fin 5 → ℝ), A ∩ Cut v h ⊆ Kc → ∀ x ∈ A ∩ Cut v h, FullH v h x :=
    fun A s x hx => full_of_cut H (C0 x (sub (s hx))) hx.2
  have zs : ∀ x ∈ Zs v h, FullH v h x := by
    intro x hx
    simp only [Zs, Set.mem_iUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    exact zp_full H hp hx
  have mx : ∀ (h a b : Fin 5), 0 < Ex v h {h, a, b} →
      (∀ U ∈ tri h, 0 < Ex v h U → Ex v h U ≤ Ex v h {h, a, b}) →
      ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := by
    intro h a b bad o U hU
    by_cases q : 0 < Ex v h U
    · exact o U hU q
    · exact le_trans (not_lt.1 q) bad.le
  have k2 : ∀ {a b c d : Fin 5}, [h, a, b, c, d].Nodup →
      2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1 →
      0 < Ex v h {h, a, c} → Ex v h {h, a, c} ≤ Ex v h {h, a, b} →
      ∀ x, (x ∈ PS v h a b c d ∨ x ∈ PZ v h a b c d ∨ x ∈ PM v h a b c d ∨
        x ∈ PL v h a b c d) → FullH v h x := by
    intro a b c d n g2 bac le x hx
    rcases hx with hx | hx | hx | hx
    exacts [(heldS n (pl_ps H n g2 bac le hx)).full, (heldS n (pl_pz H n g2 bac le hx)).full,
      (heldS n (pl_pm H n g2 bac le hx)).full, (heldS n (pl_pl H n g2 bac le hx)).full]
  cases C with
  | none s hs g =>
    rintro x (hx | hx)
    exacts [(seg_held H hs hx).full, zs x hx]
  | one a b c d T =>
    have g2 := lv_worst H T.nodup T.bad (mx _ _ _ T.bad fun U hU q => by
      rw [T.only U hU q])
    rintro x (hx | hx)
    exacts [(heldS T.nodup (pl_arm H T.nodup g2 hx)).full, zs x hx]
  | two a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl
      exacts [le_rfl, T.le])
    rintro x (((((hx | hx) | hx) | hx) | hx) | hx)
    exacts [up _ (fun y q => .inl (.inl (.inl (.inl (.inl q))))) x hx,
      k2 T.nodup g2 T.bac T.le x (.inl hx), k2 T.nodup g2 T.bac T.le x (.inr (.inl hx)),
      k2 T.nodup g2 T.bac T.le x (.inr (.inr (.inl hx))),
      k2 T.nodup g2 T.bac T.le x (.inr (.inr (.inr hx))), zs x hx]
  | k a b c d T =>
    have g2 := lv_worst H T.nodup T.bab T.worst.max
    rintro x (hx | hx)
    exacts [(heldS T.nodup (pl_arm H T.nodup g2 hx)).full, fullW T.nodup (pl_z H T.nodup g2 T.le hx)]
  | m a b c d T =>
    have g2 := lv_worst H T.nodup (lt_of_lt_of_le T.bac T.le) T.max
    rintro x (((((hx | hx) | hx) | hx) | hx) | hx)
    exacts [up _ (fun y q => .inl (.inl (.inl (.inl (.inl q))))) x hx,
      k2 T.nodup g2 T.bac T.le x (.inl hx), k2 T.nodup g2 T.bac T.le x (.inr (.inl hx)),
      k2 T.nodup g2 T.bac T.le x (.inr (.inr (.inl hx))),
      k2 T.nodup g2 T.bac T.le x (.inr (.inr (.inr hx))),
      fullW T.nodup (pl_z H T.nodup g2 T.lecd hx)]
  | d a b c d T hE =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x ((hx | hx) | hx)
    exacts [up _ (fun y q => .inl (.inl q)) x hx,
      (heldS T.nodup (pl_dlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx)).full, zs x hx]
  | n a b c d T hE =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x ((hx | hx) | hx)
    exacts [up _ (fun y q => .inl (.inl q)) x hx,
      (heldS T.nodup (pl_nlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx)).full, zs x hx]
  | p a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x (hx | hx)
    exacts [up _ (fun y q => .inl q) x hx,
      (heldS T.nodup (pl_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx)).full]
  | g a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    rintro x (hx | hx)
    exacts [up _ (fun y q => .inl q) x hx,
      fullW T.nodup (pl_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).1]
  | tail a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    have n0 := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨ha, hb, hc, -⟩, -⟩ := n0
    have Z := TL.zdata H T (h5 h a ha) (h5 h b hb) (h5 h c hc)
    have hE : W3.EE v h a b c < 0 := by
      have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
      have := Z.sc
      have := Z.r0
      linarith
    rintro x ((hx | hx) | hx)
    exacts [up _ (fun y q => .inl (.inl q)) x hx,
      (heldS T.nodup (pl_nlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx)).full,
      fullW T.nodup (pl_z H T.nodup g2 T.lecd hx)]
  | four a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    rintro x ((hx | hx) | hx)
    exacts [up _ (fun y q => .inl (.inl q)) x hx,
      (heldS T.nodup (pl_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx)).full,
      fullW T.nodup (pl_z H T.nodup g2 T.lecd hx)]
  | fourG a b c d T =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    rintro x ((hx | hx) | hx)
    exacts [up _ (fun y q => .inl (.inl q)) x hx,
      fullW T.nodup (pl_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).1,
      fullW T.nodup (pl_z H T.nodup g2 T.lecd hx)]

/-- **One player, cut pieces**: no core point and no point of `Kc` dominates a point of `Kc`
through any coalition. -/
theorem one_player_cut (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh Kc : Set (Fin 5 → ℝ)}
    (C : IsCut v h Kh Kc) {x : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∪ Kc) {y : Fin 5 → ℝ}
    (hy : y ∈ Kc) : ¬ VNM.Dominates v x y := by
  rintro ⟨S, ne, le, gt⟩
  have hx' : x ∈ VNM.core v ∪ Kh := hx.imp id fun q => C.subset q
  obtain ⟨i, j, e, c⟩ := one_player H h5 C.isPieces hx' (C.subset hy) ne le gt
  obtain ⟨hi, hj, ij⟩ := c.ne
  have hold := full_of_cutpieces H h5 C y hy i j hi hj ij
  rw [e, Finset.sum_pair ij] at le
  have a := gt i (by rw [e]; simp)
  have b := gt j (by rw [e]; simp)
  linarith

#print axioms CutP.symm
#print axioms full_of_cutpieces
#print axioms one_player_cut

end VNM.Tops
