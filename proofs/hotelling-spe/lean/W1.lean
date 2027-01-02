import WindowData
import WT1c
open IA Cert
set_option maxRecDepth 100000
namespace Win

/-- Level 1 programs, positivity conditions without `E1 < estar`, up to 12 bisections in `u`. -/
def Pw : Progs 6 := { Cert.T1c.progs 1 with condOut := Cert.T1c.condW, subs := 12 }

theorem one_b0 : eqOK (Cert.T1c.progs 1) (half b0) = true := by decide +kernel
theorem cond_b0 : condOK Pw (half b0) = true := by decide +kernel
theorem iii_b0 : iiiOK Pw (half b0) = true := by decide +kernel

theorem one_b1 : eqOK (Cert.T1c.progs 1) (half b1) = true := by decide +kernel
theorem cond_b1 : condOK Pw (half b1) = true := by decide +kernel
theorem iii_b1 : iiiOK Pw (half b1) = true := by decide +kernel

theorem one_b2 : eqOK (Cert.T1c.progs 1) (half b2) = true := by decide +kernel
theorem cond_b2 : condOK Pw (half b2) = true := by decide +kernel
theorem iii_b2 : iiiOK Pw (half b2) = true := by decide +kernel

theorem one_b3 : eqOK (Cert.T1c.progs 1) (half b3) = true := by decide +kernel
theorem cond_b3 : condOK Pw (half b3) = true := by decide +kernel
theorem iii_b3 : iiiOK Pw (half b3) = true := by decide +kernel

theorem one_b4 : eqOK (Cert.T1c.progs 1) (half b4) = true := by decide +kernel
theorem cond_b4 : condOK Pw (half b4) = true := by decide +kernel
theorem iii_b4 : iiiOK Pw (half b4) = true := by decide +kernel

theorem one_b5 : eqOK (Cert.T1c.progs 1) (half b5) = true := by decide +kernel
theorem cond_b5 : condOK Pw (half b5) = true := by decide +kernel
theorem iii_b5 : iiiOK Pw (half b5) = true := by decide +kernel

theorem one_b6 : eqOK (Cert.T1c.progs 1) (half b6) = true := by decide +kernel
theorem cond_b6 : condOK Pw (half b6) = true := by decide +kernel
theorem iii_b6 : iiiOK Pw (half b6) = true := by decide +kernel

theorem one_b7 : eqOK (Cert.T1c.progs 1) (half b7) = true := by decide +kernel
theorem cond_b7 : condOK Pw (half b7) = true := by decide +kernel
theorem iii_b7 : iiiOK Pw (half b7) = true := by decide +kernel

theorem one_bs : eqOK (Cert.T1c.progs 1) (half bs) = true := by decide +kernel

end Win
#print axioms Win.iii_b7
#print axioms Win.cond_b0
#print axioms Win.one_bs
