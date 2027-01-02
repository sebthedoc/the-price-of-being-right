import P_T2
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T2_0010

def b0 : BoxData 3 where
  v0 := ![274572415378686, 138125374497345, 147421096290733]
  sl := ![86523952421794, 183999464566225, (-102611715981071)]
  r := ![30015749263, 29811491553, 23697819590]
  C := ![![84557041077543, 389498737842021, (-171619109517845)],
    ![179816684838051, 194749368921011, (-364960492173053)],
    ![44420654228231, 204616771537053, (-367877675599972)]]
  y0 := 55614361593553
  hy := 262143999985
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T2.progs 12) b0 12 0 1 = true := by decide +kernel
theorem b0_ok : checkBox (Cert.T2.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 3 where
  v0 := ![274753368235712, 138510762925841, 147205819743778]
  sl := ![86184452516245, 183829714613450, (-102856062872391)]
  r := ![61569647406, 59407115552, 47778499251]
  C := ![![84288586120444, 390221369098638, (-171202044448626)],
    ![179785869484659, 195110684549319, (-365170538924037)],
    ![44306254632903, 205119674421622, (-367526194157826)]]
  y0 := 56204185593519
  hy := 327679999981
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T2.progs 12) b1 12 0 1 = true := by decide +kernel
theorem b1_ok : checkBox (Cert.T2.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 3 where
  v0 := ![274978561663015, 138991999639471, 146936005681000]
  sl := ![85762348752649, 183618662731652, (-103160146207287)]
  r := ![102858943305, 98884112831, 79625950406]
  C := ![![83955063615268, 391128048030914, (-170684444286193)],
    ![179749234189556, 195564024015457, (-365438328879234)],
    ![44164189165514, 205751176371384, (-367088346237631)]]
  y0 := 56941465593476
  hy := 409599999976
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_iii_1_0 : iiiRec (Cert.T2.progs 12) b2 12 0 1 = true := by decide +kernel
theorem b2_ok : checkBox (Cert.T2.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 3 where
  v0 := ![275258504007283, 139592770811578, 146597621219050]
  sl := ![85238218070494, 183356597390575, (-103538164673106)]
  r := ![174714897023, 167307840527, 134892670883]
  C := ![![83541311362726, 392266695390146, (-170043192784578)],
    ![179706368102953, 196133347695073, (-365781241609539)],
    ![43988041361483, 206545041490130, (-366543342583221)]]
  y0 := 57863065593422
  hy := 511999999970
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T2.progs 12) b3 12 0 1 = true := by decide +kernel
theorem b3_ok : checkBox (Cert.T2.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 3 where
  v0 := ![275533847048421, 140186442332120, 146261546835739]
  sl := ![84723313550987, 183099145130821, (-103909993545481)]
  r := ![96289178892, 93301562651, 74848475332]
  C := ![![83135258719509, 393399280626641, (-169414809344664)],
    ![179667132501977, 196699640313320, (-366129527557268)],
    ![43815265831255, 207335543594524, (-366006485162490)]]
  y0 := 58775065593368
  hy := 399999999976
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_iii_1_0 : iiiRec (Cert.T2.progs 12) b4 12 0 1 = true := by decide +kernel
theorem b4_ok : checkBox (Cert.T2.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 3 where
  v0 := ![275803937424353, 140771487520059, 145928716890687]
  sl := ![84218795532050, 182846886121353, (-104274763628206)]
  r := ![163229935946, 157540557857, 126542520762]
  C := ![![82737796927446, 394522622164816, (-168800627990694)],
    ![179631499561962, 197261311082408, (-366481959382590)],
    ![43646231310572, 208120426984040, (-365479045228067)]]
  y0 := 59675065593314
  hy := 499999999970
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T2.progs 12) b5 12 0 1 = true := by decide +kernel
theorem b5_ok : checkBox (Cert.T2.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 3 where
  v0 := ![276069631839392, 141349647227552, 145598209079635]
  sl := ![83723006274070, 182598991492363, (-104633643621300)]
  r := ![90200370568, 88084315511, 70398682838]
  C := ![![82347597165048, 395639800029148, (-168198551565689)],
    ![179599238767591, 197819900014574, (-366839262625513)],
    ![43480362833727, 208901809511836, (-364959349587262)]]
  y0 := 60565690593260
  hy := 390624999976
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_iii_1_0 : iiiRec (Cert.T2.progs 12) b6 12 0 1 = true := by decide +kernel
theorem b6_ok : checkBox (Cert.T2.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 3 where
  v0 := ![276330297597025, 141919433231341, 145270939986766]
  sl := ![83237072923304, 182356024816980, (-104985789237740)]
  r := ![152611930001, 148436604598, 118785266135]
  C := ![![81965524672220, 396747683141607, (-167609872875530)],
    ![179570313158855, 198373841570803, (-367200203758052)],
    ![43318019013562, 209677468065299, (-364448637852296)]]
  y0 := 61444596843206
  hy := 488281249970
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_iii_1_0 : iiiRec (Cert.T2.progs 12) b7 12 0 1 = true := by decide +kernel
theorem b7_ok : checkBox (Cert.T2.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 3 where
  v0 := ![276586759369370, 142482539605768, 144946000511448]
  sl := ![82759408181913, 182117192446284, (-105332323652955)]
  r := ![84551145827, 83203346821, 66249908365]
  C := ![![81590310423188, 397849316071590, (-167032595727413)],
    ![179544520574995, 198924658035795, (-367565549937559)],
    ![43158652028685, 210449501946058, (-363945298423488)]]
  y0 := 62314347819714
  hy := 381469726538
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_iii_1_0 : iiiRec (Cert.T2.progs 12) b8 12 0 1 = true := by decide +kernel
theorem b8_ok : checkBox (Cert.T2.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 3 where
  v0 := ![276838404401930, 143037515564402, 144624289685679]
  sl := ![82291106857202, 181883041783929, (-105672426831141)]
  r := ![142784154595, 139941512293, 111571088525]
  C := ![![81222794322996, 398941617943076, (-166467972811161)],
    ![179521815392425, 199470808971538, (-367934062511016)],
    ![43002610587724, 211215720742392, (-363450539952306)]]
  y0 := 63172654704424
  hy := 476837158172
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T2.progs 12) b9 12 0 1 = true := by decide +kernel
theorem b9_ok : checkBox (Cert.T2.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((55352217593568 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((63649491862596 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((55876505593538 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T2.box 12 b0 b0_ok y x (abs_sub_div_le 55614361593553 262143999985 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((56531865593500 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T2.box 12 b1 b1_ok y x (abs_sub_div_le 56204185593519 327679999981 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((57351065593452 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T2.box 12 b2 b2_ok y x (abs_sub_div_le 56941465593476 409599999976 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((58375065593392 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T2.box 12 b3 b3_ok y x (abs_sub_div_le 57863065593422 511999999970 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((59175065593344 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T2.box 12 b4 b4_ok y x (abs_sub_div_le 58775065593368 399999999976 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((60175065593284 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T2.box 12 b5 b5_ok y x (abs_sub_div_le 59675065593314 499999999970 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((60956315593236 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T2.box 12 b6 b6_ok y x (abs_sub_div_le 60565690593260 390624999976 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((61932878093176 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T2.box 12 b7 b7_ok y x (abs_sub_div_le 61444596843206 488281249970 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((62695817546252 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T2.box 12 b8 b8_ok y x (abs_sub_div_le 62314347819714 381469726538 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T2.box 12 b9 b9_ok y x (abs_sub_div_le 63172654704424 476837158172 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T2_0010
#print axioms Run.R_T2_0010.cover
