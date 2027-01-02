import CutStmt
import CutCLR1rjy
import CutCLR1rjx
import CutCLR1rcy
import CutCLR1rcx
import CutCLpqjrcy
import CutCLpqjrcx
import CutCLR2y
import CutCLR2x
import CutCLO2y
import CutCLO2x
import CutCLO1y
import CutCLO1x
import CutK_R1a
import CutK_R1b
import CutK_R1c
import CutK_R2
import CutK_O2
import CutK_O1
/-! The four internal statements and the stable set with the cut sets. -/
open Finset
namespace VNM.Tops
variable {v : Finset (Fin 5) → ℝ}

theorem parts : Parts v :=
  { ALLR1rj_y := @ALLR1rj_y v
    ALLR1rj_x := @ALLR1rj_x v
    ALLR1rc_y := @ALLR1rc_y v
    ALLR1rc_x := @ALLR1rc_x v
    ALLpqjrc_y := @ALLpqjrc_y v
    ALLpqjrc_x := @ALLpqjrc_x v
    ALLR2_y := @ALLR2_y v
    ALLR2_x := @ALLR2_x v
    ALLO2_y := @ALLO2_y v
    ALLO2_x := @ALLO2_x v
    ALLO1_y := @ALLO1_y v
    ALLO1_x := @ALLO1_x v
    K_R1a := @K_R1a v
    K_R1b := @K_R1b v
    K_R1c := @K_R1c v
    K_R2 := @K_R2 v
    K_O2 := @K_O2 v
    K_O1 := @K_O1 v }

theorem openLH_proved (H : Game v) (h5 : H5 v) : OpenLH' v := openLH_of parts H h5

theorem openHH_proved (H : Game v) (h5 : H5 v) : OpenHH' v := openHH_of parts H h5

theorem openR1_proved (H : Game v) (h5 : H5 v) : OpenR1 v := openR1_of parts H h5

theorem openR2_proved (H : Game v) (h5 : H5 v) : OpenR2 v := openR2_of parts H h5

/-- The stable set of the five-player game, with the cut sets. -/
theorem h5_stable_cut (H : Game v) (h5 : H5 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) : VNM.IsStable v (VNM.core v ∪ ⋃ h, Kc h) :=
  h5_stable_of_open4 H h5 (openLH_proved H h5) (openHH_proved H h5) (openR1_proved H h5)
    (openR2_proved H h5) Kh Kc C

#print axioms openR1_proved
#print axioms h5_stable_cut

end VNM.Tops
