import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0020

def b0 : BoxData 4 where
  v0 := ![87090736435094, 55084538472923, 76721633610269, 54041440959632]
  sl := ![(-377214969724342), (-311592760442117), (-359182263633897), (-323046049286006)]
  r := ![220394606, 252078500, 228399166, 242322551]
  C := ![![(-61743742670501), (-231570038255087), (-100098056959401), (-529602243671640)],
    ![(-8202670764436), (-30764134154468), (-163173079564430), (-863321743389911)],
    ![(-41192441996515), (-373461565832923), (-110554078062603), (-584923319867748)],
    ![(-12205691054115), (-45777470267957), (-148797766448455), (-1035112176248554)]]
  y0 := 144441667940405
  hy := 3388131640
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_iii_2_0 : iiiRec (Cert.T1a.progs 12) b0 11 0 2 = true := by decide +kernel
theorem b0_iii_2_1 : iiiRec (Cert.T1a.progs 12) b0 11 1 2 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T1a.progs 12) b0 12 0 1 = true := iiiRec_node _ _ _ _ _ b0_iii_2_0 b0_iii_2_1
theorem b0_ok : checkBox (Cert.T1a.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 4 where
  v0 := ![87080520042582, 55076099721951, 76711905793827, 54032692096205]
  sl := ![(-377224782299938), (-311575269636877), (-359178098990600), (-323022546201905)]
  r := ![325082028, 363132157, 335612427, 350544981]
  C := ![![(-61733876235649), (-231557810569555), (-100090347284810), (-529640266881099)],
    ![(-8201654431994), (-30763614066144), (-163154331235072), (-863351021175493)],
    ![(-41185702778597), (-373455876344876), (-110542718936044), (-584950264908650)],
    ![(-12204531319221), (-45778018871178), (-148778998638095), (-1035132420286672)]]
  y0 := 144449291236595
  hy := 4235164550
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1a.progs 12) b1 11 0 2 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1a.progs 12) b1 11 1 2 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T1a.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1a.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 4 where
  v0 := ![87067749178249, 55065551949344, 76699746181852, 54021756911994]
  sl := ![(-377237046249807), (-311553409137720), (-359172895511681), (-322993171566177)]
  r := ![488603076, 536550942, 503069665, 519547548]
  C := ![![(-61721544046064), (-231542526240874), (-100080708161760), (-529687795469523)],
    ![(-8200383868476), (-30762963344448), (-163130894971690), (-863387617030673)],
    ![(-41177279671289), (-373448765841226), (-110528518774961), (-584983944675866)],
    ![(-12203081434302), (-45778704128216), (-148755538780422), (-1035157723603578)]]
  y0 := 144458820356832
  hy := 5293955687
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1a.progs 12) b2 11 0 2 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1a.progs 12) b2 11 1 2 = true := by decide +kernel
theorem b2_iii_1_0 : iiiRec (Cert.T1a.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1a.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 4 where
  v0 := ![87051785014032, 55052368274218, 76684546914538, 54008089330056]
  sl := ![(-377252373421740), (-311526088210925), (-359166394795060), (-322956459862174)]
  r := ![744063752, 807418446, 764666547, 783520575]
  C := ![![(-61706130143151), (-231523421264420), (-100068656086699), (-529747205544210)],
    ![(-8198795432892), (-30762148986926), (-163101598312029), (-863433359699896)],
    ![(-41166752216411), (-373439879829993), (-110510766616515), (-585026041989872)],
    ![(-12201268740111), (-45779559922552), (-148726213810612), (-1035189350047369)]]
  y0 := 144470731757127
  hy := 6617444608
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1a.progs 12) b3 11 0 2 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1a.progs 12) b3 11 1 2 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T1a.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1a.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 4 where
  v0 := ![87031828896758, 55035890305982, 76665548217110, 53991007037070]
  sl := ![(-377271528065019), (-311491944388005), (-359158274572175), (-322910580525859)]
  r := ![1143219240, 1230580823, 1173390155, 1195910612]
  C := ![![(-61686864848451), (-231499540721930), (-100053586038436), (-529821467106419)],
    ![(-8196809527206), (-30761129546704), (-163064975409278), (-863490534680358)],
    ![(-41153595129911), (-373428775623778), (-110488573361550), (-585078659893548)],
    ![(-12199002344045), (-45780628450646), (-148689557368089), (-1035228878883503)]]
  y0 := 144485621007495
  hy := 8271805760
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_iii_2_0 : iiiRec (Cert.T1a.progs 12) b4 11 0 2 = true := by decide +kernel
theorem b4_iii_2_1 : iiiRec (Cert.T1a.progs 12) b4 11 1 2 = true := by decide +kernel
theorem b4_iii_1_0 : iiiRec (Cert.T1a.progs 12) b4 12 0 1 = true := iiiRec_node _ _ _ _ _ b4_iii_2_0 b4_iii_2_1
theorem b4_ok : checkBox (Cert.T1a.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 4 where
  v0 := ![87006882325523, 55015295385182, 76641800449089, 53969657583157]
  sl := ![(-377295464615192), (-311449276063927), (-359148133153259), (-322853247431137)]
  r := ![1766994343, 1891797152, 1812086758, 1840281713]
  C := ![![(-61662786485177), (-231469691102008), (-100034740738053), (-529914292450771)],
    ![(-8194326580754), (-30759852912130), (-163019193534915), (-863561998167787)],
    ![(-41137152257257), (-373414900530458), (-110460827018475), (-585144426437801)],
    ![(-12196168523185), (-45781962211003), (-148643736456235), (-1035278283344519)]]
  y0 := 144504232570455
  hy := 10339757200
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1a.progs 12) b5 11 0 2 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1a.progs 12) b5 11 1 2 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T1a.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1a.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 4 where
  v0 := ![86982194056570, 54994917771762, 76618300713459, 53948534250738]
  sl := ![(-377319144437076), (-311407064721612), (-359138107059690), (-322796529129619)]
  r := ![1092679868, 1177144637, 1121602827, 1143736048]
  C := ![![(-61638962497338), (-231440153571462), (-100016083278302), (-530006149108599)],
    ![(-8191868881099), (-30758587021330), (-162973885006186), (-863632711521466)],
    ![(-41120884474251), (-373401175613254), (-110433364480116), (-585209501539348)],
    ![(-12193363317716), (-45783279998049), (-148598392454550), (-1035327165983187)]]
  y0 := 144522650262967
  hy := 8077935312
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1a.progs 12) b6 11 0 2 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1a.progs 12) b6 11 1 2 = true := by decide +kernel
theorem b6_iii_1_0 : iiiRec (Cert.T1a.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1a.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 4 where
  v0 := ![86957829114506, 54974810992171, 76595110827715, 53927692494658]
  sl := ![(-377342505474484), (-311365420992055), (-359128222328486), (-322740574248844)]
  r := ![1687899516, 1808120668, 1731036832, 1758595805]
  C := ![![(-61615455452607), (-231411005818141), (-99997663058262), (-530096795417420)],
    ![(-8189442917724), (-30757335294525), (-162929169182961), (-863702488863058)],
    ![(-41104834453511), (-373387636785873), (-110406258203270), (-585273714181525)],
    ![(-12190594141323), (-45784578415302), (-148553644704562), (-1035375398424551)]]
  y0 := 144540825617419
  hy := 10097419140
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_iii_2_0 : iiiRec (Cert.T1a.progs 12) b7 11 0 2 = true := by decide +kernel
theorem b7_iii_2_1 : iiiRec (Cert.T1a.progs 12) b7 11 1 2 = true := by decide +kernel
theorem b7_iii_1_0 : iiiRec (Cert.T1a.progs 12) b7 12 0 1 = true := iiiRec_node _ _ _ _ _ b7_iii_2_0 b7_iii_2_1
theorem b7_ok : checkBox (Cert.T1a.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 4 where
  v0 := ![86927370816026, 54949681298464, 76566124367614, 53901645379593]
  sl := ![(-377371696699636), (-311313383359127), (-359115879593503), (-322670654557666)]
  r := ![2618206705, 2794233788, 2683512105, 2719487972]
  C := ![![(-61586076491442), (-231374572696233), (-99974626256473), (-530210100921753)],
    ![(-8186409622813), (-30755767152304), (-162873269573816), (-863789702765679)],
    ![(-41084777109475), (-373370720925318), (-110372368254024), (-585353971324798)],
    ![(-12187131438890), (-45786198597306), (-148497709488470), (-1035435679205554)]]
  y0 := 144563544810484
  hy := 12621773925
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1a.progs 12) b8 11 0 2 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1a.progs 12) b8 11 1 2 = true := by decide +kernel
theorem b8_iii_1_0 : iiiRec (Cert.T1a.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1a.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 4 where
  v0 := ![86889294630313, 54918275086619, 76529892692483, 53869094420249]
  sl := ![(-377408169989322), (-311248362900051), (-359100471752071), (-322583292273609)]
  r := ![4072504535, 4335696903, 4172380882, 4221444947]
  C := ![![(-61549360356192), (-231329033741983), (-99945812248150), (-530351729090529)],
    ![(-8182616690765), (-30753801527774), (-162803387519676), (-863898708016696)],
    ![(-41059713518427), (-373349588075485), (-110329994725991), (-585454279246817)],
    ![(-12182801135015), (-45788219382369), (-148427789646233), (-1035511014941362)]]
  y0 := 144591943801815
  hy := 15777217406
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((144438279808765 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((144607721019221 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((144445056072045 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 144441667940405 3388131640 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((144453526401145 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 144449291236595 4235164550 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((144464114312519 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 144458820356832 5293955687 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((144477349201735 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 144470731757127 6617444608 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((144493892813255 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 144485621007495 8271805760 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((144514572327655 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 144504232570455 10339757200 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((144530728198279 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 144522650262967 8077935312 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((144550923036559 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 144540825617419 10097419140 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((144576166584409 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 144563544810484 12621773925 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 144591943801815 15777217406 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0020
#print axioms Run.R_T1a_0020.cover
