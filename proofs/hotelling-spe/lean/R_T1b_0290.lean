import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0290

def b0 : BoxData 5 where
  v0 := ![87158945564087, 55140897750366, 177600366606913, 76786590423701, 54099874769208]
  sl := ![(-377120463233774), (-311719090233137), (-480678166372682), (-359194690855639), (-323197338044977)]
  r := ![162027257, 155550810, 274605216, 139505336, 151500341]
  C := ![![509048477154564, (-307957719920174), 22196376470, (-100157981911240), (-529430721868641)],
    ![67611103347449, (-40902511573265), 2948091529, (-163295470686491), (-863099235228253)],
    ![64004289932182, (-38720507136769), 231010992169899, (-278719953072804), (-1983948789836903)],
    ![120672445071375, (-205459783423706), 14808729924, (-110634420509784), (-584787250955314)],
    ![100586715381108, (-60851680956154), 4385948888, (-148924756245149), (-1034993243682077)]]
  y0 := 144390765931030
  hy := 2313055328
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T1b.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T1b.progs 12) b0 = true := by decide +kernel
theorem b0_iii_2_0 : iiiRec (Cert.T1b.progs 12) b0 11 0 2 = true := by decide +kernel
theorem b0_iii_2_1 : iiiRec (Cert.T1b.progs 12) b0 11 1 2 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T1b.progs 12) b0 12 0 1 = true := iiiRec_node _ _ _ _ _ b0_iii_2_0 b0_iii_2_1
theorem b0_ok : checkBox (Cert.T1b.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 5 where
  v0 := ![87153425296203, 55136335011848, 177593330637442, 76781332637211, 54095144000688]
  sl := ![(-377136003324529), (-311706277269912), (-480674721924147), (-359197884370035), (-323186646461505)]
  r := ![112663951, 116101158, 203697096, 99866425, 111840220]
  C := ![![509066324086866, (-307963119993314), 14353552642, (-100150822948182), (-529422169940642)],
    ![67614744851907, (-40903997763938), 1906454530, (-163286321921504), (-863124598055606)],
    ![64009031115310, (-38722696822225), 231021055816304, (-278718390771498), (-1984097339779046)],
    ![120681981568362, (-205462951101007), 9576222259, (-110626688013054), (-584786316415740)],
    ![100593765576904, (-60854879675076), 2836325723, (-148914021163158), (-1034998441984507)]]
  y0 := 144394886060833
  hy := 1807074475
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1b.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1b.progs 12) b1 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1b.progs 12) b1 11 0 2 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1b.progs 12) b1 11 1 2 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T1b.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1b.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 5 where
  v0 := ![87149821791406, 55133356762935, 177588737900849, 76777900565922, 54092056052611]
  sl := ![(-377146146500343), (-311697913792936), (-480672473681843), (-359199968856952), (-323179667803652)]
  r := ![53661781, 68860928, 118789885, 52456521, 64365622]
  C := ![![509077973856262, (-307966644702948), 9233829229, (-100146149627629), (-529416585187582)],
    ![67617121992724, (-40904967910572), 1226462329, (-163280350042484), (-863141154667771)],
    ![64012126149729, (-38724126210575), 231027625551661, (-278717371056643), (-1984194317604176)],
    ![120688207128194, (-205465019062253), 6160501246, (-110621640412660), (-584785704822581)],
    ![100598367956321, (-60856967759615), 1824687372, (-148907013676286), (-1035001833655185)]]
  y0 := 144397575495891
  hy := 882360583
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1b.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1b.progs 12) b2 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1b.progs 12) b2 11 0 2 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1b.progs 12) b2 11 1 2 = true := by decide +kernel
theorem b2_iii_1_0 : iiiRec (Cert.T1b.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1b.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 5 where
  v0 := ![87147715859756, 55131616312440, 177586053917340, 76775894855593, 54090251487842]
  sl := ![(-377152073914034), (-311693026270960), (-480671159860554), (-359201186995386), (-323175589597952)]
  r := ![46446680, 63070031, 108385468, 46653798, 58548391]
  C := ![![509084782012080, (-307968704463311), 6241761970, (-100143418441456), (-529413320567854)],
    ![67618511240707, (-40905534874237), 829053759, (-163276860086966), (-863150830675152)],
    ![64013934961119, (-38724961566631), 231031465136683, (-278716775166807), (-1984250995473203)],
    ![120691845549281, (-205466227667300), 4164290941, (-110618690532999), (-584785346834432)],
    ![100601057705452, (-60858188073773), 1233444562, (-148902918463822), (-1035003815180484)]]
  y0 := 144399147200679
  hy := 689344205
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1b.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1b.progs 12) b3 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1b.progs 12) b3 11 0 2 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1b.progs 12) b3 11 1 2 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T1b.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1b.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 5 where
  v0 := ![87146115025067, 55130293336672, 177584013706707, 76774370221191, 54088879772933]
  sl := ![(-377156579479977), (-311689311092324), (-480670161191392), (-359202112939493), (-323172489630779)]
  r := ![41206378, 58853873, 100812035, 42435601, 54314957]
  C := ![![509089957212227, (-307970270140228), 3967307452, (-100141342295976), (-529410838544510)],
    ![67619567293642, (-40905965853707), 526955226, (-163274207220230), (-863158186002567)],
    ![64015309956069, (-38725596568903), 231034383892082, (-278716322219739), (-1984294080855538)],
    ![120694611377223, (-205467146425957), 2646850752, (-110616448166369), (-584785074428728)],
    ![100603102363116, (-60859115707910), 783993933, (-148899805490544), (-1035005321147029)]]
  y0 := 144400341923568
  hy := 505378684
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T1b.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T1b.progs 12) b4 = true := by decide +kernel
theorem b4_iii_2_0 : iiiRec (Cert.T1b.progs 12) b4 11 0 2 = true := by decide +kernel
theorem b4_iii_2_1 : iiiRec (Cert.T1b.progs 12) b4 11 1 2 = true := by decide +kernel
theorem b4_iii_1_0 : iiiRec (Cert.T1b.progs 12) b4 12 0 1 = true := iiiRec_node _ _ _ _ _ b4_iii_2_0 b4_iii_2_1
theorem b4_ok : checkBox (Cert.T1b.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 5 where
  v0 := ![87145031545924, 55129397936304, 177582632864768, 76773338324136, 54087951383720]
  sl := ![(-377159628851277), (-311686796627107), (-480669485289764), (-359202739623537), (-323170391556561)]
  r := ![37289280, 55686561, 95125227, 39276822, 51137575]
  C := ![![509093459871746, (-307971329794217), 2427898538, (-100139937106345), (-529409158459060)],
    ![67620282057252, (-40906257549406), 322485353, (-163272411723284), (-863163164275340)],
    ![64016240590743, (-38726026353048), 231036359405026, (-278716015666085), (-1984323242655076)],
    ![120696483379871, (-205467768276829), 1619809527, (-110614930484424), (-584784889921892)],
    ![100604486246397, (-60859743553517), 479789085, (-148897698575130), (-1035006340270337)]]
  y0 := 144401150529463
  hy := 303227211
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1b.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1b.progs 12) b5 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1b.progs 12) b5 11 0 2 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1b.progs 12) b5 11 1 2 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T1b.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1b.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

theorem cover (y x : ℝ) (h1 : ((144388452875702 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((144401453756674 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((144393078986358 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 144390765931030 2313055328 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((144396693135308 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 144394886060833 1807074475 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((144398457856474 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 144397575495891 882360583 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((144399836544884 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 144399147200679 689344205 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((144400847302252 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 144400341923568 505378684 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 144401150529463 303227211 (le_trans (by exact div_le_div_S (by decide)) c4.le) h2) hx

end Run.R_T1b_0290
#print axioms Run.R_T1b_0290.cover
