import P_T2
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T2_0040

def b0 : BoxData 3 where
  v0 := ![278622180735363, 147043192963056, 142259432764448]
  sl := ![78980644275093, 180227810492874, (-108086399486117)]
  r := ![881918, 1013983, 637526]
  C := ![![78634416847815, 407021166008041, (-162514833103583)],
    ![179437745892572, 203510583004020, (-370846462594765)],
    ![41904796430939, 216904248653104, (-359915240031050)]]
  y0 := 69400233168299
  hy := 418669853
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T2.progs 12) b0 12 0 1 = true := by decide +kernel
theorem b0_ok : checkBox (Cert.T2.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 3 where
  v0 := ![278622368698029, 147043621880272, 142259175533368]
  sl := ![78980296105973, 180227636408314, (-108086654226624)]
  r := ![836238, 965897, 600392]
  C := ![![78634145502715, 407022049717235, (-162514420899600)],
    ![179437744395467, 203511024858618, (-370846798569876)],
    ![41904681417545, 216904872740403, (-359914864604442)]]
  y0 := 69400903040064
  hy := 251201912
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T2.progs 12) b1 12 0 1 = true := by decide +kernel
theorem b1_ok : checkBox (Cert.T2.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

theorem cover (y x : ℝ) (h1 : ((69399814498446 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((69401154241976 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((69400651838152 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T2.box 12 b0 b0_ok y x (abs_sub_div_le 69400233168299 418669853 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  exact Cert.T2.box 12 b1 b1_ok y x (abs_sub_div_le 69400903040064 251201912 (le_trans (by exact div_le_div_S (by decide)) c0.le) h2) hx

end Run.R_T2_0040
#print axioms Run.R_T2_0040.cover
