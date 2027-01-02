import AboveTops

/-!
# Lemma J0

Five players, pairs in `[7/25, 7/20]`, triples in `[9/20, 11/20]`; `h, s, x, y, z`
distinct, `t = v(hsx)`, `u = v(hsy)`.  The numbers `lh`, `ls` are only assumed to satisfy
two of the lower bounds of the levels of `h` and `s`.
-/

namespace VNM.Tops

theorem lemma_J0 (v : Finset (Fin 5) → ℝ) (H : Game v) (h s x y z : Fin 5)
    (hd : [h, s, x, y, z].Nodup) (t u lh ls : ℝ)
    (ht : t = v {h, s, x}) (hu : u = v {h, s, y})
    (ls1 : (v {s, x} + v {s, z} + u - 1) / 2 ≤ ls)
    (ls2 : (v {s, y} + v {s, z} + t - 1) / 2 ≤ ls)
    (lh1 : (v {h, x} + v {h, z} + u - 1) / 2 ≤ lh)
    (lh2 : (v {h, y} + v {h, z} + t - 1) / 2 ≤ lh)
    (J0 : (t + u + v {h, z} - v {h, s} - 1) + (t + u + v {s, z} - v {h, s} - 1)
      - v {h, s} > 0) :
    0 < t - v {h, s} - v {s, x} + ls ∧ 0 < u - v {h, s} - v {s, y} + ls ∧
    0 < t - v {h, s} - v {h, x} + lh ∧ 0 < u - v {h, s} - v {h, y} + lh := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨⟨hs, hx, hy, hz⟩, ⟨sx, sy, sz⟩, ⟨xy, xz⟩, yz⟩ := hd
  have two : ∀ a b : Fin 5, a ≠ b → 7/25 ≤ v {a, b} ∧ v {a, b} ≤ 7/20 :=
    fun a b q => H.two _ (Finset.card_pair q)
  have tu : t ≤ 11/20 :=
    ht ▸ (H.three _ (Finset.card_eq_three.mpr ⟨h, s, x, hs, hx, sx, rfl⟩)).2
  have uu : u ≤ 11/20 :=
    hu ▸ (H.three _ (Finset.card_eq_three.mpr ⟨h, s, y, hs, hy, sy, rfl⟩)).2
  have a1 := (two h s hs).1
  have b1 := (two s x sx).2
  have b2 := (two s y sy).2
  have b3 := (two h x hx).2
  have b4 := (two h y hy).2
  have c1 := (two h z hz).2
  have c2 := (two s z sz).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

end VNM.Tops

#print axioms VNM.Tops.lemma_J0
