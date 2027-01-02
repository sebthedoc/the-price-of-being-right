import P_T2
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T2_0000

def b0 : BoxData 3 where
  v0 := ![273920479694163, 136746422394654, 148185541452415]
  sl := ![87749604807611, 184612290759134, (-101731298764086)]
  r := ![350520345, 345282627, 275467571]
  C := ![![85527702711607, 386938241130848, (-173130364655758)],
    ![179937734825974, 193469120565424, (-364240879365093)],
    ![44834685611750, 202837838995418, (-369141620736063)]]
  y0 := 53508393072695
  hy := 28147497671
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T2.progs 12) b0 12 0 1 = true := by decide +kernel
theorem b0_ok : checkBox (Cert.T2.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 3 where
  v0 := ![273940219173192, 136787958069049, 148162648910652]
  sl := ![87712434276817, 184593705493737, (-101757959433082)]
  r := ![547049900, 538938456, 429999112]
  C := ![![85498230936523, 387014793940947, (-173084404787742)],
    ![179933841670878, 193507396970473, (-364261827942357)],
    ![44822105135165, 202890955670931, (-369103401537295)]]
  y0 := 53571724942454
  hy := 35184372088
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T2.progs 12) b1 12 0 1 = true := by decide +kernel
theorem b1_ok : checkBox (Cert.T2.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 3 where
  v0 := ![273964881764607, 136839871783355, 148134024799977]
  sl := ![87665998663474, 184570487687065, (-101791269033516)]
  r := ![853960857, 841494148, 671378665]
  C := ![![85461416082329, 387110524005236, (-173027000206863)],
    ![179928997390351, 193555262002618, (-364288074032020)],
    ![44806391005341, 202957384700387, (-369055646073772)]]
  y0 := 53650889779652
  hy := 43980465110
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_iii_1_0 : iiiRec (Cert.T2.progs 12) b2 12 0 1 = true := by decide +kernel
theorem b2_ok : checkBox (Cert.T2.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 3 where
  v0 := ![273995691645280, 136904754746940, 148098231491583]
  sl := ![87607997127534, 184541486919095, (-101832880698216)]
  r := ![1333184976, 1314176632, 1048386403]
  C := ![![85415436303775, 387230247604431, (-172955315081718)],
    ![179922976647846, 193615123802216, (-364320975963846)],
    ![44786766224725, 203040472835889, (-368995980647197)]]
  y0 := 53749845826149
  hy := 54975581387
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T2.progs 12) b3 12 0 1 = true := by decide +kernel
theorem b3_ok : checkBox (Cert.T2.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 3 where
  v0 := ![274034175334797, 136985844120759, 148053469292027]
  sl := ![87535562235692, 184505269473174, (-101884855755360)]
  r := ![2081341302, 2052626016, 1637173506]
  C := ![![85358022068177, 387379997446654, (-172865818777594)],
    ![179915504752017, 193689998723327, (-364362250743116)],
    ![44762263123151, 203144414013050, (-368921443911607)]]
  y0 := 53873540884269
  hy := 68719476733
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_iii_1_0 : iiiRec (Cert.T2.progs 12) b4 12 0 1 = true := by decide +kernel
theorem b4_ok : checkBox (Cert.T2.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 3 where
  v0 := ![274082235210104, 137087183469736, 147997484438791]
  sl := ![87445123100434, 184460049905545, (-101949762944618)]
  r := ![3249106883, 3206228548, 2556594571]
  C := ![![85286348550856, 387567333726052, (-172754120020044)],
    ![179906249224258, 193783666863026, (-364414074455432)],
    ![44731677671255, 203274467047958, (-368828343158861)]]
  y0 := 54028159706918
  hy := 85899345916
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T2.progs 12) b5 12 0 1 = true := by decide +kernel
theorem b5_ok : checkBox (Cert.T2.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 3 where
  v0 := ![274142240244339, 137213822751010, 147927453263783]
  sl := ![87332236940591, 184403606825623, (-102030800871433)]
  r := ![5071351277, 5008302795, 3992104915]
  C := ![![85196903505562, 387801736857485, (-172614763931198)],
    ![179894811437014, 193900868428743, (-364479213808756)],
    ![44693513458230, 203437231075349, (-368712076424916)]]
  y0 := 54221433235229
  hy := 107374182395
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_iii_1_0 : iiiRec (Cert.T2.progs 12) b6 12 0 1 = true := by decide +kernel
theorem b6_ok : checkBox (Cert.T2.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 3 where
  v0 := ![274217137636343, 137372067402206, 147839836105151]
  sl := ![87191382599340, 184333179654998, (-102131948653882)]
  r := ![7913966378, 7823225976, 6232985496]
  C := ![![85085325766160, 388095104507762, (-172440985007432)],
    ![179880719549186, 194047552253881, (-364561199990654)],
    ![44645913334003, 203640995026845, (-368566912810001)]]
  y0 := 54463025145617
  hy := 134217727993
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_iii_1_0 : iiiRec (Cert.T2.progs 12) b7 12 0 1 = true := by decide +kernel
theorem b7_ok : checkBox (Cert.T2.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 3 where
  v0 := ![274310589563439, 137569788309746, 147730192688769]
  sl := ![87015708695353, 184245342703005, (-102258150497981)]
  r := ![12346546337, 12219997707, 9730287190]
  C := ![![84946209003489, 388462382439178, (-172224408616307)],
    ![179863424935879, 194231191219589, (-364664560722337)],
    ![44586576519423, 203896182569259, (-368385721988808)]]
  y0 := 54765015033601
  hy := 167772159991
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_iii_1_0 : iiiRec (Cert.T2.progs 12) b8 12 0 1 = true := by decide +kernel
theorem b8_ok : checkBox (Cert.T2.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 3 where
  v0 := ![274427139809075, 137816807112553, 147592948239029]
  sl := ![86796728387865, 184135852549260, (-102415540678589)]
  r := ![19255006578, 19087059166, 15186949842]
  C := ![![84772865035783, 388922367999997, (-171954693602470)],
    ![179842305883383, 194461183999999, (-364795133347036)],
    ![44512658890216, 204215920911149, (-368159642348671)]]
  y0 := 55142502393580
  hy := 209715199988
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T2.progs 12) b9 12 0 1 = true := by decide +kernel
theorem b9_ok : checkBox (Cert.T2.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((53480245575024 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((55352217593568 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((53536540570366 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T2.box 12 b0 b0_ok y x (abs_sub_div_le 53508393072695 28147497671 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((53606909314542 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T2.box 12 b1 b1_ok y x (abs_sub_div_le 53571724942454 35184372088 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((53694870244762 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T2.box 12 b2 b2_ok y x (abs_sub_div_le 53650889779652 43980465110 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((53804821407536 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T2.box 12 b3 b3_ok y x (abs_sub_div_le 53749845826149 54975581387 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((53942260361002 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T2.box 12 b4 b4_ok y x (abs_sub_div_le 53873540884269 68719476733 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((54114059052834 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T2.box 12 b5 b5_ok y x (abs_sub_div_le 54028159706918 85899345916 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((54328807417624 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T2.box 12 b6 b6_ok y x (abs_sub_div_le 54221433235229 107374182395 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((54597242873610 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T2.box 12 b7 b7_ok y x (abs_sub_div_le 54463025145617 134217727993 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((54932787193592 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T2.box 12 b8 b8_ok y x (abs_sub_div_le 54765015033601 167772159991 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T2.box 12 b9 b9_ok y x (abs_sub_div_le 55142502393580 209715199988 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T2_0000
#print axioms Run.R_T2_0000.cover
