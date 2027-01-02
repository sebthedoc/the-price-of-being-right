import TwoG
import H5Ext

/-! The assembled stability statement: what is still a named hypothesis, and the games without a
joint couple, where no cut acts. -/

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- Every game with (H5) has a family of piece lists with their cuts. -/
theorem exists_cut (h5 : H5 v) : ∃ Kh Kc : Fin 5 → Set (Fin 5 → ℝ), ∀ h, IsCut v h (Kh h) (Kc h) := by
  choose Kh P using fun h => exists_pieces h5 h
  choose Kc C using fun h => IsCut.exists_of (P h)
  exact ⟨Kh, Kc, C⟩

/-- Stability of the core plus the cut pieces, with the five statements that are not proved. -/
theorem stable_of_open (H : Game v) (h5 : H5 v) (O1 : OpenLH' v) (O2 : OpenHH' v) (R1 : OpenR1 v)
    (R2 : OpenR2 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ)) (C : ∀ h, IsCut v h (Kh h) (Kc h))
    (cut : CutsHarmless v Kh Kc) : VNM.IsStable v (VNM.core v ∪ ⋃ h, Kc h) := by
  have sub : VNM.core v ∪ (⋃ h, Kc h) ⊆ VNM.imputations v := by
    rintro x (hx | hx)
    · exact hx.1
    obtain ⟨h, hx⟩ := Set.mem_iUnion.1 hx
    exact imp_of_pieces (C h).isPieces x ((C h).subset hx)
  have int := internal_of_four H h5 O1 O2 R1 R2 Kh Kc C
  refine ⟨sub, fun y hy => ⟨fun m ⟨x, hx, d⟩ => int x hx y m d, fun n => ?_⟩⟩
  by_contra out
  exact n (h5_external_cut H h5 Kh Kc (fun h => (C h).isPieces) cut y hy out)

/-- Without a joint couple the cut lists are the piece lists. -/
theorem cut_eq {h : Fin 5} {Kh Kc : Set (Fin 5 → ℝ)} (C : IsCut v h Kh Kc)
    (no : ∀ i j, ¬CutP v h i j) : Kc = Kh := by
  have u : Cut v h = Set.univ := Set.eq_univ_of_forall fun x i j c => absurd c (no i j)
  cases C <;> simp only [u, Set.inter_univ, K2, MK]

/-- Games without a joint couple: external stability is proved, so only the internal cases remain. -/
theorem stable_no_joint (H : Game v) (h5 : H5 v) (O1 : OpenLH' v) (O2 : OpenHH' v)
    (R1 : OpenR1 v) (R2 : OpenR2 v) (no : ∀ h i j, ¬CutP v h i j)
    (Kh : Fin 5 → Set (Fin 5 → ℝ)) (P : ∀ h, IsPieces v h (Kh h)) :
    VNM.IsStable v (VNM.core v ∪ ⋃ h, Kh h) := by
  have C : ∀ h, IsCut v h (Kh h) (Kh h) := fun h => by
    obtain ⟨Kc, C⟩ := IsCut.exists_of (P h)
    have e := cut_eq C (no h)
    rw [e] at C
    exact C
  refine stable_of_open H h5 O1 O2 R1 R2 Kh Kh C fun z _ n m => ?_
  rcases m with m | ⟨x, hx, d⟩
  · exact absurd (Or.inr m) n
  · exact ⟨x, Or.inr hx, d⟩

#print axioms stable_of_open
#print axioms stable_no_joint

end VNM.Tops
