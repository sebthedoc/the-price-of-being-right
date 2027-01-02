import TwoF
import R3A

/-! R3 is proved, so internal stability needs only `OpenLH'`, `OpenHH'`, `OpenR1`, `OpenR2`. -/

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

theorem internal_of_four (H : Game v) (h5 : H5 v) (O1 : OpenLH' v) (O2 : OpenHH' v)
    (R1 : OpenR1 v) (R2 : OpenR2 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) :
    ∀ x ∈ VNM.core v ∪ ⋃ h, Kc h, ∀ y ∈ VNM.core v ∪ ⋃ h, Kc h, ¬ VNM.Dominates v x y :=
  internal_of_five H h5 O1 O2 R1 R2 (openR3 H h5) Kh Kc C

#print axioms internal_of_four

end VNM.Tops
