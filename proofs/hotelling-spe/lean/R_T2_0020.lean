import P_T2
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T2_0020

def b0 : BoxData 3 where
  v0 := ![277086026866370, 143586009890619, 144304911822852]
  sl := ![81830647664696, 181652812187676, (-106007178994793)]
  r := ![79304345806, 78632461197, 62378102597]
  C := ![![80861763193268, 400027596887645, (-165914101983648)],
    ![179502021573858, 200013798443822, (-368306546105038)],
    ![42849372083390, 211978204107355, (-362962808818851)]]
  y0 := 64022020892417
  hy := 372529029821
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T2.progs 12) b0 12 0 1 = true := by decide +kernel
theorem b0_ok : checkBox (Cert.T2.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 3 where
  v0 := ![277329033251159, 144126608241562, 143988748628231]
  sl := ![81379093944356, 181427035327506, (-106335783696178)]
  r := ![133678387607, 132007376417, 104856286038]
  C := ![![80508032291816, 401104221926636, (-165372196958438)],
    ![179485085306339, 200552110963318, (-368681757998939)],
    ![42699275554331, 212734794411216, (-362483283414931)]]
  y0 := 64860211209514
  hy := 465661287276
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T2.progs 12) b1 12 0 1 = true := by decide +kernel
theorem b1_ok : checkBox (Cert.T2.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 3 where
  v0 := ![277630907119801, 144801414124069, 143592172754666]
  sl := ![80818564358850, 181146770534753, (-106744135112388)]
  r := ![303768175032, 293128386001, 235079447825]
  C := ![![80069370317527, 402456906120190, (-164701244997934)],
    ![179467526636200, 201228453060095, (-369161452831002)],
    ![42513194088035, 213686313431796, (-361886317356937)]]
  y0 := 65907949105885
  hy := 582076609095
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_iii_1_0 : iiiRec (Cert.T2.progs 12) b2 12 0 1 = true := by decide +kernel
theorem b2_ok : checkBox (Cert.T2.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 3 where
  v0 := ![277927590288406, 145468167688346, 143198236344493]
  sl := ![80268079837229, 180871528273943, (-107145637136933)]
  r := ![124956271398, 124532332222, 98466274527]
  C := ![![79639038950558, 403803061041607, (-164044193870771)],
    ![179454083297685, 201901530520804, (-369647861391990)],
    ![42330696436252, 214634242479918, (-361298173712353)]]
  y0 := 66944773065835
  hy := 454747350855
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T2.progs 12) b3 12 0 1 = true := by decide +kernel
theorem b3_ok : checkBox (Cert.T2.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 3 where
  v0 := ![278157967632540, 145988365719768, 142889447267117]
  sl := ![79840875972977, 180657926341817, (-107457536810578)]
  r := ![69736626151, 70301713102, 55308773165]
  C := ![![79305399676911, 404859985912962, (-163535575739577)],
    ![179446290872219, 202429992956481, (-370035995174032)],
    ![42189233469215, 215379186506994, (-360840444779285)]]
  y0 := 67754791784545
  hy := 355271367855
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_iii_1_0 : iiiRec (Cert.T2.progs 12) b4 12 0 1 = true := by decide +kernel
theorem b4_ok : checkBox (Cert.T2.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 3 where
  v0 := ![278307685899551, 146327596710993, 142687400422163]
  sl := ![79563352136837, 180519164423746, (-107660300209379)]
  r := ![12322022000, 12908640035, 9992520263]
  C := ![![79088807349664, 405552382105992, (-163205767304738)],
    ![179442482431832, 202776191052996, (-370293206001652)],
    ![42097409862755, 215867521871352, (-360542475126173)]]
  y0 := 68283535499985
  hy := 173472347585
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T2.progs 12) b5 12 0 1 = true := by decide +kernel
theorem b5_ok : checkBox (Cert.T2.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 3 where
  v0 := ![278394940173062, 146525722657316, 142569148195068]
  sl := ![79401651060461, 180438313885558, (-107778493450310)]
  r := ![7508904362, 7876836118, 6093250582]
  C := ![![78962662515555, 405957927120386, (-163013822222128)],
    ![179440723132723, 202978963560193, (-370444931924697)],
    ![42043934823627, 216153661556461, (-360368635673590)]]
  y0 := 68592533119120
  hy := 135525271550
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_iii_1_0 : iiiRec (Cert.T2.progs 12) b6 12 0 1 = true := by decide +kernel
theorem b6_ok : checkBox (Cert.T2.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 3 where
  v0 := ![278462984176884, 146680446854201, 142476673434664]
  sl := ![79275568840680, 180375272775668, (-107870677821662)]
  r := ![4577614231, 4806917421, 3716444557]
  C := ![![78864331954361, 406275226004849, (-162864270545853)],
    ![179439587713675, 203137613002424, (-370564193416974)],
    ![42002252437920, 216377596551554, (-360232973054305)]]
  y0 := 68833937509068
  hy := 105879118398
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_iii_1_0 : iiiRec (Cert.T2.progs 12) b7 12 0 1 = true := by decide +kernel
theorem b7_ok : checkBox (Cert.T2.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 3 where
  v0 := ![278516068370639, 146801287540902, 142404372551705]
  sl := ![79177217063944, 180326096887300, (-107942603103420)]
  r := ![2791529808, 2933767493, 2267232995]
  C := ![![78787644928881, 406523400818829, (-162747679685033)],
    ![179438846423380, 203261700409414, (-370657809700046)],
    ![41969745713706, 216552782792759, (-360127077270786)]]
  y0 := 69022534688714
  hy := 82718061248
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_iii_1_0 : iiiRec (Cert.T2.progs 12) b8 12 0 1 = true := by decide +kernel
theorem b8_ok : checkBox (Cert.T2.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 3 where
  v0 := ![278557494570680, 146895671414221, 142347853971047]
  sl := ![79100470959457, 180287723835056, (-107998737644298)]
  r := ![1702829005, 1790757646, 1383403687]
  C := ![![78727814521722, 406717461438562, (-162656742953339)],
    ![179438356187598, 203358730719281, (-370731218130319)],
    ![41944384855999, 216689791706681, (-360044401235024)]]
  y0 := 69169876235312
  hy := 64623485350
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T2.progs 12) b9 12 0 1 = true := by decide +kernel
theorem b9_ok : checkBox (Cert.T2.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((63649491862596 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((69234499720662 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((64394549922238 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T2.box 12 b0 b0_ok y x (abs_sub_div_le 64022020892417 372529029821 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((65325872496790 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T2.box 12 b1 b1_ok y x (abs_sub_div_le 64860211209514 465661287276 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((66490025714980 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T2.box 12 b2 b2_ok y x (abs_sub_div_le 65907949105885 582076609095 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((67399520416690 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T2.box 12 b3 b3_ok y x (abs_sub_div_le 66944773065835 454747350855 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((68110063152400 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T2.box 12 b4 b4_ok y x (abs_sub_div_le 67754791784545 355271367855 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((68457007847570 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T2.box 12 b5 b5_ok y x (abs_sub_div_le 68283535499985 173472347585 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((68728058390670 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T2.box 12 b6 b6_ok y x (abs_sub_div_le 68592533119120 135525271550 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((68939816627466 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T2.box 12 b7 b7_ok y x (abs_sub_div_le 68833937509068 105879118398 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((69105252749962 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T2.box 12 b8 b8_ok y x (abs_sub_div_le 69022534688714 82718061248 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T2.box 12 b9 b9_ok y x (abs_sub_div_le 69169876235312 64623485350 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T2_0020
#print axioms Run.R_T2_0020.cover
