import N4h
namespace VNM.Tops
variable {v : Finset (Fin 5) → ℝ}

theorem core_rows (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (hx : x ∈ VNM.core v) : v {h, a} ≤ x h + x a ∧
    v {h, b} ≤ x h + x b ∧
    v {h, c} ≤ x h + x c ∧
    v {h, d} ≤ x h + x d ∧
    v {a, b} ≤ x a + x b ∧
    v {a, c} ≤ x a + x c ∧
    v {a, d} ≤ x a + x d ∧
    v {b, c} ≤ x b + x c ∧
    v {b, d} ≤ x b + x d ∧
    v {c, d} ≤ x c + x d ∧
    v {h, a, b} ≤ x h + x a + x b ∧
    v {h, a, c} ≤ x h + x a + x c ∧
    v {h, a, d} ≤ x h + x a + x d ∧
    v {h, b, c} ≤ x h + x b + x c ∧
    v {h, b, d} ≤ x h + x b + x d ∧
    v {h, c, d} ≤ x h + x c + x d ∧
    v {a, b, c} ≤ x a + x b + x c ∧
    v {a, b, d} ≤ x a + x b + x d ∧
    v {a, c, d} ≤ x a + x c + x d ∧
    v {b, c, d} ≤ x b + x c + x d ∧
    x a ≤ 1 - v (Finset.univ.erase a) ∧
    x b ≤ 1 - v (Finset.univ.erase b) ∧
    x c ≤ 1 - v (Finset.univ.erase c) ∧
    x d ≤ 1 - v (Finset.univ.erase d) ∧
    x h ≤ 1 - v (Finset.univ.erase h) := by
  have C := hx.2
  have tot := (sum5 x n).symm.trans (hx.1.1.trans H.univ)
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  have two : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ x p + x q := fun p q e => by
    have := C {p, q}
    rwa [Finset.sum_pair e] at this
  have three : ∀ p q r : Fin 5, p ≠ q → p ≠ r → q ≠ r → v {p, q, r} ≤ x p + x q + x r :=
    fun p q r e f g => by
      have := C {p, q, r}
      rwa [sum3 x p q r (by simp [e, f, g])] at this
  have four : ∀ r, x r ≤ 1 - v (Finset.univ.erase r) := fun r => by
    have := C (Finset.univ.erase r)
    have s := Finset.sum_erase_add Finset.univ x (Finset.mem_univ r)
    rw [hx.1.1, H.univ] at s
    linarith
  exact ⟨two h a ha, two h b hb, two h c hc, two h d hd, two a b ab, two a c ac, two a d ad, two b c bc, two b d bd, two c d cd, three h a b ha hb ab, three h a c ha hc ac, three h a d ha hd ad, three h b c hb hc bc, three h b d hb hd bd, three h c d hc hd cd, three a b c ab ac bc, three a b d ab ad bd, three a c d ac ad cd, three b c d bc bd cd, four a, four b, four c, four d, four h⟩

end VNM.Tops
