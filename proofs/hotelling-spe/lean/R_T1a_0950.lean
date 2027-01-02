import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0950

def b0 : BoxData 4 where
  v0 := ![26859962650014, 14183998724934, 23111560162217, 13350424823476]
  sl := ![(-408912347562564), (-231712477666262), (-351601931405437), (-221093196854404)]
  r := ![10102579163, 10956172673, 9950830537, 10048569732]
  C := ![![(-14949241113601), (-165488990197106), (-37069511378690), (-742648827203520)],
    ![(-1905496554548), (-21093960438518), (-51067429008559), (-1023082442983241)],
    ![(-10321886820487), (-350370509784508), (-36528811814038), (-731816477851623)],
    ![(-3813554191199), (-42216272208583), (-44201041314499), (-1143681529454610)]]
  y0 := 187125550543114
  hy := 11158349913
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_iii_4_0 : iiiRec (Cert.T1a.progs 12) b0 10 0 4 = true := by decide +kernel
theorem b0_iii_4_1 : iiiRec (Cert.T1a.progs 12) b0 10 1 4 = true := by decide +kernel
theorem b0_iii_2_0 : iiiRec (Cert.T1a.progs 12) b0 11 0 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_0 b0_iii_4_1
theorem b0_iii_4_2 : iiiRec (Cert.T1a.progs 12) b0 10 2 4 = true := by decide +kernel
theorem b0_iii_4_3 : iiiRec (Cert.T1a.progs 12) b0 10 3 4 = true := by decide +kernel
theorem b0_iii_2_1 : iiiRec (Cert.T1a.progs 12) b0 11 1 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_2 b0_iii_4_3
theorem b0_iii_1_0 : iiiRec (Cert.T1a.progs 12) b0 12 0 1 = true := iiiRec_node _ _ _ _ _ b0_iii_2_0 b0_iii_2_1
theorem b0_ok : checkBox (Cert.T1a.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 4 where
  v0 := ![26823489370541, 14163332942869, 23080198872788, 13330706546421]
  sl := ![(-408915898232331), (-231669499454029), (-351601860260587), (-221043190688703)]
  r := ![22503507325, 24328010583, 22163569163, 22382600740]
  C := ![![(-14926671074986), (-165452124416042), (-37022353041790), (-742775966034754)],
    ![(-1902260824569), (-21085283720482), (-50998523111364), (-1023178543720076)],
    ![(-10306775552853), (-350360167063296), (-36480564300754), (-731906109787208)],
    ![(-3808148336689), (-42210766836853), (-44140356801323), (-1143748540704044)]]
  y0 := 187150656830418
  hy := 13947937391
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_iii_4_0 : iiiRec (Cert.T1a.progs 12) b1 10 0 4 = true := by decide +kernel
theorem b1_iii_4_1 : iiiRec (Cert.T1a.progs 12) b1 10 1 4 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1a.progs 12) b1 11 0 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_0 b1_iii_4_1
theorem b1_iii_4_2 : iiiRec (Cert.T1a.progs 12) b1 10 2 4 = true := by decide +kernel
theorem b1_iii_4_3 : iiiRec (Cert.T1a.progs 12) b1 10 3 4 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1a.progs 12) b1 11 1 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_2 b1_iii_4_3
theorem b1_iii_1_0 : iiiRec (Cert.T1a.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1a.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 4 where
  v0 := ![26791419097182, 14145165221835, 23052623706457, 13313372459767]
  sl := ![(-408919005139804), (-231631709465388), (-351601798410670), (-220999226266634)]
  r := ![4939869296, 5377589613, 4866330091, 4923806252]
  C := ![![(-14906830876386), (-165419712329634), (-36980879912326), (-742887758699752)],
    ![(-1899416970951), (-21077653025938), (-50937934357703), (-1023263047756096)],
    ![(-10293491144377), (-350351075362895), (-36438138062324), (-731984927900240)],
    ![(-3803395373987), (-42205923838413), (-44086999777127), (-1143807469017495)]]
  y0 := 187172732140199
  hy := 8127372390
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_iii_4_0 : iiiRec (Cert.T1a.progs 12) b2 10 0 4 = true := by decide +kernel
theorem b2_iii_4_1 : iiiRec (Cert.T1a.progs 12) b2 10 1 4 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1a.progs 12) b2 11 0 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_0 b2_iii_4_1
theorem b2_iii_4_2 : iiiRec (Cert.T1a.progs 12) b2 10 2 4 = true := by decide +kernel
theorem b2_iii_4_3 : iiiRec (Cert.T1a.progs 12) b2 10 3 4 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1a.progs 12) b2 11 1 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_2 b2_iii_4_3
theorem b2_iii_1_0 : iiiRec (Cert.T1a.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1a.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

theorem cover (y x : ℝ) (h1 : ((187114392193201 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((187180859512589 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((187136708893027 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 187125550543114 11158349913 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((187164604767809 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 187150656830418 13947937391 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 187172732140199 8127372390 (le_trans (by exact div_le_div_S (by decide)) c1.le) h2) hx

end Run.R_T1a_0950
#print axioms Run.R_T1a_0950.cover
