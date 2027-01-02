import CutA1

/-!
The second couple `(hab, hbd)` of a player of type P or four-cycle with `sigma > 0`: `h` serves its
partner `b`.  Below the level `sigma - (Delta - e)` the two-bad point with `al = 0` lies on no piece
and the point R1 of [J.5] is taken; when `z` is unsafe at `h` there, the partner at `a` is never the
more unsafe one, so no recursion between partners is needed.
-/

set_option maxHeartbeats 8000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace PG

/-- R1, pair `hb`, as a demand at the level `y`. -/
theorem r1pb (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d) (y : ℝ) (ly : lv v h ≤ y)
    (low : y - lv v h ≤ Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} -
      (Ex v h {h, a, b} - Ex v h {h, a, c})) :
    ∃ x ∈ Upp v h a b c d ∩ Cut v h, x h = y ∧ x b = v {h, b} - y := by
  have F := facts H T
  obtain ⟨ja, jb⟩ := ljG H T
  obtain ⟨J4a, J4b⟩ := j4 H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  obtain ⟨k, hk⟩ : ∃ w, w = y - lv v h := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have I : InUp (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d}) k
      (Ex v h {h, a, c} + k) 0 0 (Ex v h {h, a, b} - Ex v h {h, a, c} + 2 * k) :=
    ⟨k0, by linarith, le_rfl, le_rfl, by linarith, by ring,
      Or.inr ⟨by linarith, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith,
        by linarith⟩))⟩⟩
  obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mkUp H T _ _ _ _ _ I
  refine ⟨x, ⟨mx, cutG H T mx (fun _ => ?_) (fun _ => ?_)⟩, by linarith, by linarith⟩
  · linarith
  · linarith

theorem serve_pab (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : Upp v h a b c d ∩ Cut v h ⊆ K) :
    PaP v b h a d c K := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  intro y ly yL h2 _
  have e : v {b, h} = v {h, b} := by rw [Finset.pair_comm]
  rw [e] at h2 ⊢
  by_cases low : y - lv v h ≤ Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} -
      (Ex v h {h, a, b} - Ex v h {h, a, c})
  · obtain ⟨x, m, q1, q2⟩ := r1pb H T y ly low
    exact ⟨x, s1 m, q1, q2⟩
  obtain ⟨x, t, q1, q2⟩ := tb_pt H nb y ly yL (by linarith)
  refine ⟨x, s1 (tbPb H T t (Or.inr ?_)), q1, q2⟩
  rw [q1, q2]
  linarith [not_le.1 low]

/-- `z` unsafe at `h` through the couple at `b`, and `h` the more unsafe of the two. -/
theorem serve_srb (H : Game v) {h a b c d : Fin 5} (T : BadG v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : Upp v h a b c d ∩ Cut v h ⊆ K) (s2 : Low v h a b c d ⊆ K)
    (hK : VNM.core v ⊆ K) (J : 0 < Jc v h b a d c) : SrvP v b h a d c K := by
  intro z hz P2 lzh U0 more zK
  suffices ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z by
    obtain ⟨x, hx, dm⟩ := this
    exact ⟨x, hx.elim id (fun q => hK q), dm⟩
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨ja, jb⟩ := ljG H T
  obtain ⟨J4a, J4b⟩ := j4 H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have h1 : Arm v h (lv v h) := arm_of_four n (arm_of_bad H nab T.bab) (arm_of_bad' H nab T.bab)
    (arm_of_bad' H nac T.bac) (arm_of_bad' H nbd T.bbd)
  have hba : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have La : Lc v h a b c d = lv v h + Ex v h {h, a, c} := by
    have f3 := F.f3
    have dD := F.dD
    have Eac := F.Eac
    have Eab := F.Eab
    unfold Lc; linarith
  have Lb : Lc v h b a d c = lv v h + Ex v h {h, b, d} := by
    have f3 := F.f3
    have dD := F.dD
    have Ebd := F.Ebd
    have Eab := F.Eab
    unfold Lc; rw [hba]; linarith
  have Ja : CutP v h a d →
      0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 := by
    intro C
    obtain ⟨u, w, m, bu, bw, J⟩ := C
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨-, hu, hw, -⟩, ⟨au, aw, -⟩, ⟨uw, -⟩, -⟩ := m0
    have only : ∀ x : Fin 5, h ≠ x → a ≠ x → 0 < Ex v h {h, a, x} → x = b ∨ x = c := by
      intro x hx ax q
      have xm : x ∈ ({h, a, x} : Finset (Fin 5)) := by simp
      rcases T.only _ (tri_mem h a x (by simp [ha, hx, ax])) q with o | o | o <;> rw [o] at xm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm ax, false_or] at xm
      · exact Or.inl xm
      · exact Or.inr xm
      · rcases xm with r | r
        · exact Or.inl r
        · have am : a ∈ ({h, a, x} : Finset (Fin 5)) := by simp
          rw [o] at am
          simp [Ne.symm ha, ab, ad] at am
    rcases only u hu au bu with r | r <;> rcases only w hw aw bw with s | s <;>
      rw [r, s] at J uw
    · exact absurd rfl uw
    · exact J
    · linarith
    · exact absurd rfl uw
  have Jb : CutP v h b c →
      0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 := by
    intro C
    obtain ⟨u, w, m, bu, bw, J⟩ := C
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨-, hu, hw, -⟩, ⟨bu', bw', -⟩, ⟨uw, -⟩, -⟩ := m0
    have only : ∀ x : Fin 5, h ≠ x → b ≠ x → 0 < Ex v h {h, b, x} → x = a ∨ x = d := by
      intro x hx bx q
      have xm : x ∈ ({h, b, x} : Finset (Fin 5)) := by simp
      rcases T.only _ (tri_mem h b x (by simp [hb, hx, bx])) q with o | o | o <;> rw [o] at xm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm bx, false_or,
          or_false] at xm
      · exact Or.inl xm
      · rcases xm with r | r
        · exact Or.inl r
        · have bm : b ∈ ({h, b, x} : Finset (Fin 5)) := by simp
          rw [o] at bm
          simp [Ne.symm hb, Ne.symm ab, bc] at bm
      · exact Or.inr xm
    rcases only u hu bu' bu with r | r <;> rcases only w hw bw' bw with s | s <;>
      rw [r, s] at J uw
    · exact absurd rfl uw
    · exact J
    · linarith
    · exact absurd rfl uw
  have na : [h, a, b, c, d].Nodup := n
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  have rcd : Ex v h {h, c, d} ≤ 0 := by
    by_contra q
    have q := not_le.1 q
    have m : ({h, c, d} : Finset (Fin 5)) ∈ tri h := tri_mem h c d (by simp [hc, hd, cd])
    have mc : c ∈ ({h, c, d} : Finset (Fin 5)) := by simp
    have md : d ∈ ({h, c, d} : Finset (Fin 5)) := by simp
    rcases T.only _ m q with r | r | r <;> rw [r] at mc md
    · simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at mc
    · simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at md
    · simp [Ne.symm hc, Ne.symm bc, cd] at mc
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  obtain ⟨D, hD⟩ : ∃ w, w = Ex v h {h, a, b} := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ w, w = Ex v h {h, a, c} := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ w, w = Ex v h {h, b, d} := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ w, w = Ex v h {h, c, d} := ⟨_, rfl⟩
  rw [← hD, ← he] at e1
  rw [← he, ← he'] at e2
  rw [← he'] at e0
  rw [← hD, ← he, ← he'] at sg
  rw [← hr] at rcd
  rw [← hD, ← he, ← he'] at J4a J4b
  rw [← he] at La
  rw [← he'] at Lb
  obtain ⟨ka, hka⟩ : ∃ w, w = v {h, a} + v {h, d} - v {a, d} - 2 * lv v h := ⟨_, rfl⟩
  obtain ⟨kb, hkb⟩ : ∃ w, w = v {h, b} + v {h, c} - v {b, c} - 2 * lv v h := ⟨_, rfl⟩
  rw [← hka] at J4a
  rw [← hkb] at J4b
  have ka0 : 0 ≤ ka := by linarith
  have kb0 : 0 ≤ kb := by linarith
  have mk : ∀ k al be ga de : ℝ, InUp D e e' r k al be ga de →
      ∃ x ∈ Upp v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧ x c = v {h, c} - (lv v h + k) + ga ∧
        x d = v {h, d} - (lv v h + k) + de := by
    intro k al be ga de I
    rw [hD, he, he', hr] at I
    exact mkUp H T k al be ga de I
  have C : CutP v h b c := ⟨a, d, by
      simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd],
    by rw [hba]; exact T.bab, T.bbd, J⟩
  have lz : Lev v h (z h) := (lev_lv h).mono lzh
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have L := lv_le h _ lz
  obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
  have k00 : 0 ≤ k0 := by linarith
  obtain ⟨sa, hsa⟩ : ∃ w, w = z h + z a - v {h, a} := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ w, w = z h + z b - v {h, b} := ⟨_, rfl⟩
  obtain ⟨sc, hsc⟩ : ∃ w, w = z h + z c - v {h, c} := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
  have sa0 : 0 ≤ sa := by rw [hsa]; linarith [P2 h a ha]
  have sb0 : 0 ≤ sb := by rw [hsb]; linarith [P2 h b hb]
  have sc0 : 0 ≤ sc := by rw [hsc]; linarith [P2 h c hc]
  have sd0 : 0 ≤ sd := by rw [hsd]; linarith [P2 h d hd]
  have total : sa + sb + sc + sd = D + 3 * k0 := by
    have f3 := F.f3
    have dD := F.dD
    rw [← hD] at dD
    linarith
  have sub : (∃ x ∈ K, VNM.Dominates v x z) → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z :=
    fun ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  have ub : k0 + sb < e' := by
    have U := U0
    rw [Lb] at U
    linarith
  by_cases nw : (e + e' - D ≤ k0 ∨ sb < D - e - (e + e' - D) + k0)
  · have u : k0 + sb < e' := ub
    have w := nw
    refine sub ?_
    have U0 : 0 < Lc v h b a d c - z h - (z h + z b - v {h, b}) := by rw [Lb]; linarith
    by_cases side : v {b, c} - z b ≤ v {h, c} - z h
    · obtain ⟨del, del0, dp⟩ : ∃ del : ℝ, 0 < del ∧ ∀ t, 0 ≤ t → t ≤ del →
          e + e' - D ≤ k0 + t ∨ sb + 2 * t ≤ D - e - (e + e' - D) + (k0 + t) := by
        by_cases s : e + e' - D ≤ k0
        · exact ⟨1, one_pos, fun t t0 _ => Or.inl (by linarith)⟩
        have w' := w.resolve_left s
        exact ⟨D - e - (e + e' - D) + k0 - sb, by linarith, fun t _ t1 => Or.inr (by linarith)⟩
      refine joint_case_del H nb z hz P2 L U0 side K del del0 (fun x t x1 x2 x3 => ?_) zK
      refine s1 (tbPb H T t ?_)
      rcases dp (x h - z h) (by linarith) x3 with q | q
      · exact Or.inl (by rw [← hD, ← he, ← he']; linarith)
      · exact Or.inr (by rw [← hD, ← he, ← he']; linarith)
    exact absurd more.le side
  by_cases A1 : CutP v h a d ∧ k0 + sa < e
  · obtain ⟨C, u⟩ := A1
    refine sub ?_
    have U0 : 0 < Lc v h a b c d - z h - (z h + z a - v {h, a}) := by rw [La]; linarith
    by_cases side : v {a, d} - z a ≤ v {h, d} - z h
    · exact joint_case_ge H na z hz P2 L U0 side K (fun x t _ => s1 (tbPa H T t)) zK
    exfalso
    have := not_le.1 side
    have J1 := Ja C
    have J2 := J
    unfold Jc at J2
    obtain ⟨nw1, nw2⟩ := not_or.1 nw
    have f3 := F.f3
    have dD := F.dD
    have Eac := F.Eac
    have Eab := F.Eab
    have Ebd := F.Ebd
    have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
      fun i j n' => H.two _ (Finset.card_pair n')
    have := two h a ha
    have := two h b hb
    have := two h c hc
    have := two h d hd
    have := two a b ab
    have := two a c ac
    have := two a d ad
    have := two b c bc
    have := two b d bd
    have := two c d cd
    have := H.three {h, a, b} (Finset.card_eq_three.mpr ⟨h, a, b, ha, hb, ab, rfl⟩)
    have := H.three {h, a, c} (Finset.card_eq_three.mpr ⟨h, a, c, ha, hc, ac, rfl⟩)
    have := H.three {h, b, d} (Finset.card_eq_three.mpr ⟨h, b, d, hb, hd, bd, rfl⟩)
    linarith
  by_cases B1 : CutP v h b c ∧ k0 + sb < e' ∧
      (e + e' - D ≤ k0 ∨ sb < D - e - (e + e' - D) + k0)
  · obtain ⟨C, u, w⟩ := B1
    refine sub ?_
    have U0 : 0 < Lc v h b a d c - z h - (z h + z b - v {h, b}) := by rw [Lb]; linarith
    by_cases side : v {b, c} - z b ≤ v {h, c} - z h
    · obtain ⟨del, del0, dp⟩ : ∃ del : ℝ, 0 < del ∧ ∀ t, 0 ≤ t → t ≤ del →
          e + e' - D ≤ k0 + t ∨ sb + 2 * t ≤ D - e - (e + e' - D) + (k0 + t) := by
        by_cases s : e + e' - D ≤ k0
        · exact ⟨1, one_pos, fun t t0 _ => Or.inl (by linarith)⟩
        have w' := w.resolve_left s
        exact ⟨D - e - (e + e' - D) + k0 - sb, by linarith, fun t _ t1 => Or.inr (by linarith)⟩
      refine joint_case_del H nb z hz P2 L U0 side K del del0 (fun x t x1 x2 x3 => ?_) zK
      refine s1 (tbPb H T t ?_)
      rcases dp (x h - z h) (by linarith) x3 with q | q
      · exact Or.inl (by rw [← hD, ← he, ← he']; linarith)
      · exact Or.inr (by rw [← hD, ← he, ← he']; linarith)
    exact absurd more.le side
  have ca : CutP v h a d → e ≤ k0 + sa := fun C => not_lt.1 fun q => A1 ⟨C, q⟩
  have cb : CutP v h b c → e' ≤ k0 + sb ∨
      (k0 < e + e' - D ∧ D - e - (e + e' - D) + k0 ≤ sb) := fun C => by
    by_cases u : k0 + sb < e'
    · exact Or.inr ⟨not_le.1 fun q => B1 ⟨C, u, Or.inl q⟩, not_lt.1 fun q => B1 ⟨C, u, Or.inr q⟩⟩
    · exact Or.inl (not_lt.1 u)
  -- `z` itself is a point of an upper piece
  have onz : InUp D e e' r k0 sa sb sc sd → False := by
    intro I
    apply zK
    rw [hD, he, he', hr] at I
    exact s1 ⟨⟨hz, k0, sa, sb, sc, sd, I, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩, fun i j C => P2 i j C.ne.2.2⟩
  -- a point of the upper pieces with excesses above `sig`
  have finish : ∀ eta al be ga de : ℝ, 0 < eta → InUp D e e' r (k0 + eta) al be ga de →
      (CutP v h a d → 2 * (k0 + eta) - ka ≤ al + de) →
      (CutP v h b c → 2 * (k0 + eta) - kb ≤ be + ga) →
      (sa + eta < al ∧ sb + eta < be ∧ al + be ≤ D + (k0 + eta)) ∨
      (sa + eta < al ∧ sc + eta < ga ∧ al + ga ≤ e + (k0 + eta)) ∨
      (sb + eta < be ∧ sd + eta < de ∧ be + de ≤ e' + (k0 + eta)) ∨
      (sc + eta < ga ∧ sd + eta < de ∧ ga + de ≤ (k0 + eta) + r) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
    intro eta al be ga de eta0 I cA cB way
    obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk _ _ _ _ _ I
    have gh : z h < x h := by rw [xh]; linarith
    have x_ab : v {h, a, b} = v {h, a} + v {h, b} - lv v h + D := by
      have := F.Eab; rw [← hD] at this; linarith
    have x_ac : v {h, a, c} = v {h, a} + v {h, c} - lv v h + e := by
      have := F.Eac; rw [← he] at this; linarith
    have x_bd : v {h, b, d} = v {h, b} + v {h, d} - lv v h + e' := by
      have := F.Ebd; rw [← he'] at this; linarith
    have x_cd : v {h, c, d} = v {h, c} + v {h, d} - lv v h + r := by
      have : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
        unfold Ex; rw [X_triple h c d (by simp [hc, hd, cd])]
      rw [← hr] at this; linarith
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
    have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
    have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
    have xk : x ∈ K := s1 ⟨mx, cutG H T mx
      (fun C => by rw [xa, xd]; linarith [cA C])
      (fun C => by rw [xb, xc]; linarith [cB C])⟩
    refine ⟨x, Or.inl xk, ?_⟩
    rcases way with ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩
    · exact dom_triple nab (by rw [xh, xa, xb]; linarith) gh (by rw [xa]; linarith)
        (by rw [xb]; linarith)
    · exact dom_triple nac (by rw [xh, xa, xc]; linarith) gh (by rw [xa]; linarith)
        (by rw [xc]; linarith)
    · exact dom_triple nbd (by rw [xh, xb, xd]; linarith) gh (by rw [xb]; linarith)
        (by rw [xd]; linarith)
    · exact dom_triple ncd (by rw [xh, xc, xd]; linarith) gh (by rw [xc]; linarith)
        (by rw [xd]; linarith)
  -- a small `eta` under three positive gaps
  have room : ∀ g1 g2 g3 : ℝ, 0 < g1 → 0 < g2 → 0 < g3 →
      ∃ eta, 0 < eta ∧ 4 * eta < g1 ∧ 4 * eta < g2 ∧ 4 * eta < g3 := by
    intro g1 g2 g3 p1 p2 p3
    obtain ⟨eta, x1, x2⟩ := exists_between (show (0:ℝ) < min (g1 / 4) (min (g2 / 4) (g3 / 4)) from
      lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    have y1 := x2.trans_le (min_le_left _ _)
    have y2 := x2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have y3 := x2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨eta, x1, by linarith, by linarith, by linarith⟩
  rcases le_or_gt (e + e' - D) k0 with big | small
  · -- `k0 >= sigma`: the points of `U`
    have upU : ∀ k al be ga de : ℝ, e + e' - D ≤ k → k ≤ e → 0 ≤ al → 0 ≤ be →
        al + be ≤ D + k → ga = max 0 (be - (D - e)) → de = max 0 (al - (D - e')) →
        al + be + ga + de = D + 3 * k → InUp D e e' r k al be ga de :=
      fun k al be ga de s ke al0 be0 top eg ed t =>
        ⟨by linarith, al0, be0, eg ▸ le_max_left _ _, ed ▸ le_max_left _ _, t,
          Or.inl ⟨s, ke, top, eg, ed⟩⟩
    by_cases u1 : k0 + sa < e
    · obtain ⟨be0, hbe0⟩ : ∃ w, w = (D + 3 * k0 + (D - e) - sa) / 2 := ⟨_, rfl⟩
      have b0 : 0 ≤ be0 - (D - e) := by linarith
      by_cases on : sd = 0 ∧ be0 = sb
      · exfalso
        obtain ⟨s0, s1⟩ := on
        refine onz (upU _ _ _ _ _ big (by linarith) sa0 sb0 (by linarith) ?_ ?_ total)
        · rw [max_eq_right (by linarith)]; linarith
        · rw [max_eq_left (by linarith)]; exact s0
      have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e - k0 - sa →
          (sb + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 ∨
            sc + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 - (D - e)) →
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro eta eta0 sm way
        obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
        obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
        rw [← hal, ← hbe] at way
        have I := upU (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (max_eq_right (by linarith)).symm
          (max_eq_left (by linarith)).symm (by linarith)
        refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
        rcases way with w | w
        · exact Or.inl ⟨by linarith, w, by linarith⟩
        · exact Or.inr (Or.inl ⟨by linarith, w, by linarith⟩)
      have pos : sb < be0 ∨ sc < be0 - (D - e) := by
        by_contra q
        rw [not_or, not_lt, not_lt] at q
        exact on ⟨by linarith, by linarith⟩
      rcases pos with p | p
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e - k0 - sa) (be0 - sb) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inl (by linarith))
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e - k0 - sa) (be0 - (D - e) - sc) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inr (by linarith))
    by_cases u2 : k0 + sb < e'
    · obtain ⟨al0, hal0⟩ : ∃ w, w = (D + 3 * k0 + (D - e') - sb) / 2 := ⟨_, rfl⟩
      have a0 : 0 ≤ al0 - (D - e') := by linarith
      by_cases on : sc = 0 ∧ al0 = sa
      · exfalso
        obtain ⟨s0, s1⟩ := on
        refine onz (upU _ _ _ _ _ big (by linarith) sa0 sb0 (by linarith) ?_ ?_ total)
        · rw [max_eq_left (by linarith)]; exact s0
        · rw [max_eq_right (by linarith)]; linarith
      have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e' - k0 - sb →
          (sa + eta < (D + 3 * (k0 + eta) + (D - e') - (sb + 2 * eta)) / 2 ∨
            sd + eta < (D + 3 * (k0 + eta) + (D - e') - (sb + 2 * eta)) / 2 - (D - e')) →
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro eta eta0 sm way
        obtain ⟨be, hbe⟩ : ∃ w, w = sb + 2 * eta := ⟨_, rfl⟩
        obtain ⟨al, hal⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e') - be) / 2 := ⟨_, rfl⟩
        rw [← hbe, ← hal] at way
        have I := upU (k0 + eta) al be 0 (al - (D - e')) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (max_eq_left (by linarith)).symm
          (max_eq_right (by linarith)).symm (by linarith)
        refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
        rcases way with w | w
        · exact Or.inl ⟨w, by linarith, by linarith⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, w, by linarith⟩))
      have pos : sa < al0 ∨ sd < al0 - (D - e') := by
        by_contra q
        rw [not_or, not_lt, not_lt] at q
        exact on ⟨by linarith, by linarith⟩
      rcases pos with p | p
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e' - k0 - sb) (al0 - sa) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inl (by linarith))
      · obtain ⟨eta, x1, x2, x3, -⟩ := room (e' - k0 - sb) (al0 - (D - e') - sd) 1 (by linarith)
          (by linarith) one_pos
        exact point eta x1 x2 (Or.inr (by linarith))
    have q' : Ex v h {h, b, d} ≤ z h - lv v h + (z h + z b - v {h, b}) := by
      rw [← he', ← hk0, ← hsb]; linarith
    exact absurd q' (not_le.2 (by rw [← he', ← hk0, ← hsb]; exact ub))
  -- `k0 < sigma`: the faces
  have low : ∀ k al be ga de : ℝ, 0 ≤ k → k ≤ e + e' - D → 0 ≤ al → 0 ≤ be → 0 ≤ ga →
      0 ≤ de → al + be + ga + de = D + 3 * k →
      ((de = 0 ∧ ga = be - (D - e) ∧ al + be ≤ D + k) ∨
        (ga = 0 ∧ de = al - (D - e') ∧ e + k ≤ al) ∨
        (al + ga = e + k ∧ be + de = D - e + 2 * k ∧ D + k ≤ al + be ∧ k + r ≤ ga + de) ∨
        (al = e + k ∧ ga = 0 ∧ be + de = D - e + 2 * k ∧ D - e - (e + e' - D) + k ≤ be ∧
          be ≤ D - e)) → InUp D e e' r k al be ga de :=
    fun k al be ga de k0' ks al0 be0 ga0 de0 t way =>
      ⟨k0', al0, be0, ga0, de0, t, Or.inr ⟨ks, way⟩⟩
  by_cases u1 : k0 + sa < e
  · -- `G1`
    obtain ⟨be0, hbe0⟩ : ∃ w, w = (D + 3 * k0 + (D - e) - sa) / 2 := ⟨_, rfl⟩
    have b0 : 0 ≤ be0 - (D - e) := by linarith
    by_cases on : sd = 0 ∧ be0 = sb
    · exfalso
      obtain ⟨s0, s1⟩ := on
      exact onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
        (Or.inl ⟨s0, by linarith, by linarith⟩))
    have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e - k0 - sa → 4 * eta < e + e' - D - k0 →
        (sb + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 ∨
          sc + eta < (D + 3 * (k0 + eta) + (D - e) - (sa + 2 * eta)) / 2 - (D - e)) →
        ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro eta eta0 sm sm2 way
      obtain ⟨al, hal⟩ : ∃ w, w = sa + 2 * eta := ⟨_, rfl⟩
      obtain ⟨be, hbe⟩ : ∃ w, w = (D + 3 * (k0 + eta) + (D - e) - al) / 2 := ⟨_, rfl⟩
      rw [← hal, ← hbe] at way
      have I := low (k0 + eta) al be (be - (D - e)) 0 (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (Or.inl ⟨rfl, rfl, by linarith⟩)
      refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
      rcases way with w | w
      · exact Or.inl ⟨by linarith, w, by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, w, by linarith⟩)
    have pos : sb < be0 ∨ sc < be0 - (D - e) := by
      by_contra q
      rw [not_or, not_lt, not_lt] at q
      exact on ⟨by linarith, by linarith⟩
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e - k0 - sa) (e + e' - D - k0) (be0 - sb)
        (by linarith) (by linarith) (by linarith)
      exact point eta x1 x2 x3 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e - k0 - sa) (e + e' - D - k0) (be0 - (D - e) - sc)
        (by linarith) (by linarith) (by linarith)
      exact point eta x1 x2 x3 (Or.inr (by linarith))
  have u1 := not_lt.1 u1
  -- `G2`, when `sig_b < B - sigma + k0`
  have g2 : sb < D - e - (e + e' - D) + k0 →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
    intro sbl
    obtain ⟨al0, hal0⟩ : ∃ w, w = (D + 3 * k0 + (D - e') - sb) / 2 := ⟨_, rfl⟩
    have big : e + k0 ≤ al0 := by linarith
    by_cases on : al0 = sa ∧ al0 - (D - e') = sd
    · exfalso
      obtain ⟨s0, s1⟩ := on
      exact onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
        (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    have point : ∀ eta : ℝ, 0 < eta → 4 * eta < e + e' - D - k0 →
        4 * eta < D - e - (e + e' - D) + k0 - sb →
        (sa + eta < al0 + eta / 2 ∨ sd + eta < al0 + eta / 2 - (D - e')) →
        ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro eta eta0 sm sm2 way
      have I := low (k0 + eta) (al0 + eta / 2) (sb + 2 * eta) 0 (al0 + eta / 2 - (D - e'))
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))
      refine finish eta _ _ _ _ eta0 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) ?_
      rcases way with w | w
      · exact Or.inl ⟨w, by linarith, by linarith⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, w, by linarith⟩))
    have pos : sa < al0 ∨ sd < al0 - (D - e') := by
      by_contra q
      rw [not_or, not_lt, not_lt] at q
      exact on ⟨by linarith, by linarith⟩
    rcases pos with p | p
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0)
        (D - e - (e + e' - D) + k0 - sb) (al0 - sa) (by linarith) (by linarith) (by linarith)
      exact point eta x1 x2 x3 (Or.inl (by linarith))
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0)
        (D - e - (e + e' - D) + k0 - sb) (al0 - (D - e') - sd) (by linarith) (by linarith)
        (by linarith)
      exact point eta x1 x2 x3 (Or.inr (by linarith))
  -- a point of `F`, the face of `G3` with `ga + de = 2 k`
  have Fpt : ∀ k q : ℝ, 0 ≤ k → k ≤ e + e' - D → 0 ≤ q → q ≤ 2 * k →
      InUp D e e' r k (e + k - q) (D - e + q) q (2 * k - q) := fun k q k0' ks q0 qk =>
    low _ _ _ _ _ k0' ks (by linarith) (by linarith) q0 (by linarith) (by ring)
      (Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by linarith, by linarith⟩)))
  rcases lt_trichotomy (e + k0 - sa - sc) 0 with DS | DS | DS
  · -- `D_S < 0`
    rcases le_or_gt (D - e) sb with b1 | b1
    · obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (D - e + 2 * k0 - sb - sd) 1
        (by linarith) (by linarith) one_pos
      have I := Fpt (k0 + eta) (sb + 2 * eta - (D - e)) (by linarith) (by linarith)
        (by linarith) (by linarith)
      refine finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))
    rcases lt_or_ge sd (e + e' - D + k0) with d1 | d1
    swap
    · exact g2 (by linarith)
    obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (D - e + 2 * k0 - sb - sd)
      (min (e + e' - D + k0 - sd) (D - e - sb)) (by linarith) (by linarith)
      (lt_min (by linarith) (by linarith))
    have y1 := x4.trans_le (min_le_left _ _)
    have y2 := x4.trans_le (min_le_right _ _)
    obtain ⟨be, hbe⟩ : ∃ w, w = max (sb + 2 * eta) (D - e - (e + e' - D) + (k0 + eta)) :=
      ⟨_, rfl⟩
    have l1 : sb + 2 * eta ≤ be := hbe ▸ le_max_left _ _
    have l2 : D - e - (e + e' - D) + (k0 + eta) ≤ be := hbe ▸ le_max_right _ _
    have l3 : be ≤ D - e := by rw [hbe]; exact max_le (by linarith) (by linarith)
    have l4 : sd + eta < D - e + 2 * (k0 + eta) - be := by
      have : be < D - e + 2 * (k0 + eta) - sd - eta := by
        rw [hbe]; exact max_lt (by linarith) (by linarith)
      linarith
    have I := low (k0 + eta) (e + (k0 + eta)) be 0 (D - e + 2 * (k0 + eta) - be)
      (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by ring)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, l2, l3⟩)))
    exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inr (Or.inl
      ⟨by linarith, l4, by linarith⟩)))
  · -- `D_S = 0`
    rcases lt_or_ge sb (D - e - (e + e' - D) + k0) with b1 | b1
    · exact g2 b1
    rcases lt_trichotomy (D + k0 - sa - sb) 0 with DT | DT | DT
    · rcases le_or_gt (k0 + r) (sc + sd) with c1 | c1
      · exact (onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
          (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, c1⟩))))).elim
      obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (k0 + r - sc - sd) (e - k0)
        (by linarith) (by linarith) (by linarith)
      have I := low (k0 + eta) (e + (k0 + eta) - (sc + 2 * eta))
        (D - e + 2 * (k0 + eta) - (k0 + eta + r - (sc + 2 * eta))) (sc + 2 * eta)
        (k0 + eta + r - (sc + 2 * eta)) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by ring)
        (Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by linarith, by linarith⟩)))
      exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩)))
    · have I := Fpt k0 sc k00 small.le sc0 (by linarith)
      have e4 : e + k0 - sc = sa := by linarith
      have e5 : D - e + sc = sb := by linarith
      have e6 : 2 * k0 - sc = sd := by linarith
      rw [e4, e5, e6] at I
      exact (onz I).elim
    rcases eq_or_lt_of_le sc0 with c1 | c1
    · exact (onz (low _ _ _ _ _ k00 small.le sa0 sb0 sc0 sd0 total
        (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, b1,
          by linarith⟩))))).elim
    obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (D + k0 - sa - sb) sc
      (by linarith) DT c1
    have I := Fpt (k0 + eta) (sc - eta) (by linarith) (by linarith) (by linarith) (by linarith)
    exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · -- `D_S > 0`
    obtain ⟨eta, x1, x2, x3, x4⟩ := room (e + e' - D - k0) (e + k0 - sa - sc) 1
      (by linarith) DS one_pos
    have I := Fpt (k0 + eta) (e + (k0 + eta) - (sa + 2 * eta)) (by linarith) (by linarith)
      (by linarith) (by linarith)
    exact finish eta _ _ _ _ x1 I (fun C => by have := ca C; linarith) (fun C => by rcases cb C with q | ⟨q1, q2⟩ <;> linarith) (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))

end PG

namespace FG

open PG in
/-- R1, pair `hb`, as a demand at the level `y`. -/
theorem r1pb4 (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) (y : ℝ)
    (ly : lv v h ≤ y)
    (low : y - lv v h ≤ Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} -
      (Ex v h {h, a, b} - Ex v h {h, a, c})) :
    ∃ x ∈ Upp4 v h a b c d ∩ Cut v h, x h = y ∧ x b = v {h, b} - y := by
  have F := factsG H T
  obtain ⟨ja, jb⟩ := ljF H T
  obtain ⟨J4a, J4b⟩ := j4F H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have sg := T.sig
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebd := F.Ebd
  obtain ⟨k, hk⟩ : ∃ w, w = y - lv v h := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have I : InUp (Ex v h {h, a, b}) (Ex v h {h, a, c}) (Ex v h {h, b, d}) (Ex v h {h, c, d}) k
      (Ex v h {h, a, c} + k) 0 0 (Ex v h {h, a, b} - Ex v h {h, a, c} + 2 * k) :=
    ⟨k0, by linarith, le_rfl, le_rfl, by linarith, by ring,
      Or.inr ⟨by linarith, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring, by linarith,
        by linarith⟩))⟩⟩
  obtain ⟨x, mx, xh, xa, xb, xc, xd⟩ := mk4 H T _ _ _ _ _ (Or.inl I)
  refine ⟨x, ⟨mx, cutF4 H T (fun _ => ?_) ?_⟩, by linarith, by linarith⟩
  · linarith
  · linarith

theorem serve_pab (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : Upp4 v h a b c d ∩ Cut v h ⊆ K) : PaP v b h a d c K := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  intro y ly yL h2 _
  have e : v {b, h} = v {h, b} := by rw [Finset.pair_comm]
  rw [e] at h2 ⊢
  by_cases low : y - lv v h ≤ Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} -
      (Ex v h {h, a, b} - Ex v h {h, a, c})
  · obtain ⟨x, m, q1, q2⟩ := r1pb4 H T y ly low
    exact ⟨x, s1 m, q1, q2⟩
  obtain ⟨x, t, q1, q2⟩ := tb_pt H nb y ly yL (by linarith)
  have on : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ x h - lv v h ∨
      x b + x h - v {h, b} ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
        (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (x h - lv v h) := by
    refine Or.inr ?_
    rw [q1, q2]
    linarith [not_le.1 low]
  obtain ⟨m, c1, c2⟩ := tbPb4 H T t on
  exact ⟨x, s1 ⟨m, cutF4 H T (fun _ => c1) c2⟩, q1, q2⟩

theorem serve_srb (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : Upp4 v h a b c d ∩ Cut v h ⊆ K) (s2 : PG.Low v h a b c d ⊆ K)
    (s3 : ZK v h a b c d ⊆ K)
    (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
    (J : 0 < Jc v h b a d c) : SrvP v b h a d c K := by
  intro z hz P2 lzh U0 more zK
  have lz : Lev v h (z h) := (lev_lv h).mono lzh
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata4 H T h5a h5b h5c
    (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) (by linarith)
  have D := Z.D
  have H' := cut_game H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have F := factsG H T
  have e1 := T.le1
  have e2 := T.le2
  have e0 := T.bbd
  have lecd := T.lecd
  have bcd := T.bcd
  have bac := T.bac
  have sg := T.sig
  obtain ⟨ka0', kb0'⟩ := ljF H T
  obtain ⟨J4a, J4b⟩ := j4F H T
  have hba : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have La : Lc v h a b c d = lv v h + Ex v h {h, a, c} := by
    have := F.f3
    have := F.dD
    have := F.Eac
    have := F.Eab
    unfold Lc; linarith
  have Lb : Lc v h b a d c = lv v h + Ex v h {h, b, d} := by
    have := F.f3
    have := F.dD
    have := F.Ebd
    have := F.Eab
    unfold Lc; rw [hba]; linarith
  have na : [h, a, b, c, d].Nodup := n
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  have tbA : ∀ x, TB v h a b c d x → x ∈ K := fun x t => by
    obtain ⟨m, q1, q2⟩ := tbPa4 H T t
    exact s1 ⟨m, cutF4 H T (fun _ => q1) q2⟩
  have tbB : ∀ x, TB v h b a d c x → (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}
        ≤ x h - lv v h ∨
      x b + x h - v {h, b} ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
        (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (x h - lv v h)) → x ∈ K :=
    fun x t on => by
      obtain ⟨m, q1, q2⟩ := tbPb4 H T t on
      exact s1 ⟨m, cutF4 H T (fun _ => q1) q2⟩
  obtain ⟨ka, hka⟩ : ∃ w, w = v {h, a} + v {h, d} - v {a, d} - 2 * lv v h := ⟨_, rfl⟩
  obtain ⟨kb, hkb⟩ : ∃ w, w = v {h, b} + v {h, c} - v {b, c} - 2 * lv v h := ⟨_, rfl⟩
  rw [← hka] at J4a
  rw [← hkb] at J4b
  have ka0 : 0 ≤ ka := by linarith
  have kb0 : 0 ≤ kb := by linarith
  have notb : ¬ 0 < 2 * v {h, b, a} + 2 * v {h, b, d} + v {h, c} + v {b, c} - 3 * v {h, b} - 2 →
      2 * Ex v h {h, b, d} ≤ kb := fun J => by
    have := F.f3
    have := F.dD
    have := F.Ebd
    have := F.Eab
    rw [hba] at J
    linarith [not_lt.1 J]
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  have zfin : ∀ (z x : Fin 5 → ℝ), x ∈ ZK v h a b c d → VNM.Dominates v x z →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z x xm q => ⟨x, Or.inl (s3 xm), q⟩
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have L := lzh
  have ub : z h - lv v h + (z h + z b - v {h, b}) < Ex v h {h, b, d} := by
    have U := U0
    rw [Lb] at U
    linarith
  by_cases nw : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ z h - lv v h ∨
      z h + z b - v {h, b} < Ex v h {h, a, b} - Ex v h {h, a, c} -
        (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (z h - lv v h)
  · have u := ub
    have w := nw
    have side : v {b, c} - z b ≤ v {h, c} - z h := more.le
    obtain ⟨del, del0, dp⟩ : ∃ del : ℝ, 0 < del ∧ ∀ t, 0 ≤ t → t ≤ del →
        Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ z h - lv v h + t ∨
          z h + z b - v {h, b} + 2 * t ≤ Ex v h {h, a, b} - Ex v h {h, a, c} -
            (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (z h - lv v h + t) := by
      by_cases s : Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ≤ z h - lv v h
      · exact ⟨1, one_pos, fun t t0 _ => Or.inl (by linarith)⟩
      have w' := w.resolve_left s
      exact ⟨_, sub_pos.2 w', fun t _ t1 => Or.inr (by linarith)⟩
    refine joint_case_del H nb z hz P2 L U0 side K del del0 (fun x t x1 x2 x3 => ?_) zK
    refine tbB x t ?_
    rcases dp (x h - z h) (by linarith) x3 with q | q
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨nw1, nw2⟩ := not_or.1 nw
  by_cases A1 : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 ∧
      z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c}
  · obtain ⟨Ja, u⟩ := A1
    have U0a : 0 < Lc v h a b c d - z h - (z h + z a - v {h, a}) := by rw [La]; linarith
    by_cases side : v {a, d} - z a ≤ v {h, d} - z h
    · exact joint_case_ge H na z hz P2 L U0a side K (fun x t _ => tbA x t) zK
    exfalso
    unfold Jc at J
    have := not_le.1 side
    have F := factsG H T
    have f3 := F.f3
    have dD := F.dD
    have Eac := F.Eac
    have Eab := F.Eab
    have Ebd := F.Ebd
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
    have := P2 h c hc
    have := P2 h d hd
    have := P2 h a ha
    have := P2 h b hb
    have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
      fun i j n' => H.two _ (Finset.card_pair n')
    have := two h a ha
    have := two h b hb
    have := two h c hc
    have := two h d hd
    have := two a b ab
    have := two a c ac
    have := two a d ad
    have := two b c bc
    have := two b d bd
    have := two c d cd
    have := H.three {h, a, b} (Finset.card_eq_three.mpr ⟨h, a, b, ha, hb, ab, rfl⟩)
    have := H.three {h, a, c} (Finset.card_eq_three.mpr ⟨h, a, c, ha, hc, ac, rfl⟩)
    have := H.three {h, b, d} (Finset.card_eq_three.mpr ⟨h, b, d, hb, hd, bd, rfl⟩)
    linarith
  · have ca : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 →
        Ex v h {h, a, c} ≤ z h - lv v h + (z h + z a - v {h, a}) :=
      fun Ja => not_lt.1 fun q => A1 ⟨Ja, q⟩
    have cb : Ex v h {h, b, d} ≤ z h - lv v h + (z h + z b - v {h, b}) ∨
        (z h - lv v h < Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b} ∧
          Ex v h {h, a, b} - Ex v h {h, a, c} -
            (Ex v h {h, a, c} + Ex v h {h, b, d} - Ex v h {h, a, b}) + (z h - lv v h)
              ≤ z h + z b - v {h, b}) ∨ 2 * Ex v h {h, b, d} ≤ kb :=
      Or.inr (Or.inl ⟨not_le.1 nw1, not_lt.1 nw2⟩)
    exact b2C H T z hz K s1 zK P2 lz (Or.inr (Or.inr ub)) ka kb hka hkb ka0 kb0 J4a J4b ca cb

end FG

#print axioms PG.serve_pab
#print axioms PG.serve_srb
#print axioms FG.serve_pab
#print axioms FG.serve_srb

end VNM.Tops
