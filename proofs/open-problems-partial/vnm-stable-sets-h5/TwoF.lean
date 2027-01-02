import TwoKK
import G3A

/-! What is left of internal stability: `OpenTight` (O3) is proved; `OpenHL` is reduced to R1, R2, R3;
`OpenLH`, `OpenHH` to what K1 and K2 leave. -/

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- O3 of H5-INTERNAL-BY-HAND-v2, with Theorem U's table. -/
theorem openTight (H : Game v) (h5 : H5 v) : OpenTight v :=
  openTight_of_G3 H h5 (openG3 H h5)

/-- Internal stability of the core plus all cut pieces, given the five cases that are left. -/
theorem internal_of_five (H : Game v) (h5 : H5 v) (O1 : OpenLH' v) (O2 : OpenHH' v)
    (R1 : OpenR1 v) (R2 : OpenR2 v) (R3 : OpenR3 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) :
    ∀ x ∈ VNM.core v ∪ ⋃ h, Kc h, ∀ y ∈ VNM.core v ∪ ⋃ h, Kc h, ¬ VNM.Dominates v x y :=
  internal_of_open H h5 (openLH_of' H h5 O1) (openHH_of' H h5 O2) (openTight H h5)
    (openHL_of_R H h5 R1 R2 R3) Kh Kc C

#print axioms openTight
#print axioms internal_of_five

end VNM.Tops
