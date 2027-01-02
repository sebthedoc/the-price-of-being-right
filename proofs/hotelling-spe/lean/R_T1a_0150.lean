import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0150

def b0 : BoxData 4 where
  v0 := ![74774411655894, 45377342829888, 65231353911210, 44074294403671]
  sl := ![(-387948986538672), (-292138161798558), (-355291378313133), (-297032616587497)]
  r := ![25898350506, 27642459538, 26229439375, 26585855141]
  C := ![![(-50426793048969), (-217155002934939), (-89949824305291), (-574632952779699)],
    ![(-6925059337780), (-29821671970294), (-140498435421621), (-897556292419629)],
    ![(-33594469006958), (-367289102803879), (-96476692078189), (-616329013107889)],
    ![(-10716206375862), (-46147646643760), (-126474789210543), (-1058477033855930)]]
  y0 := 153499363491782
  hy := 31147482785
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
  v0 := ![74677810440626, 45304623686613, 65142896043090, 44000362407454]
  sl := ![(-388024520011596), (-291996642417427), (-355268683657046), (-296844744385404)]
  r := ![55284730691, 58943711723, 55978784151, 56829131116]
  C := ![![(-50342260498543), (-217044207130420), (-89863814114726), (-574980684707011)],
    ![(-6914681304174), (-29811762649542), (-140320084714958), (-897817872325665)],
    ![(-33538537982908), (-367245293183490), (-96363567144330), (-616568419260732)],
    ![(-10703814631506), (-46148125589898), (-126302038710534), (-1058653748623274)]]
  y0 := 153569445328048
  hy := 38934353481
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
  v0 := ![74582196989089, 45232696706932, 65055365161341, 43927246562052]
  sl := ![(-388099148421377), (-291856713868645), (-355246324896916), (-296659009922822)]
  r := ![24592102216, 26252174713, 24903338243, 25241311921]
  C := ![![(-50258652705162), (-216934575141400), (-89778589742452), (-575324790440009)],
    ![(-6904405020900), (-29801916469984), (-140143550562159), (-898076691669928)],
    ![(-33483228346168), (-367201991191962), (-96251561455730), (-616805293811125)],
    ![(-10691539266739), (-46148561563000), (-126131089147204), (-1058828579487068)]]
  y0 := 153638797145185
  hy := 30417463656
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
  v0 := ![74487823597216, 45161749920149, 64968991390559, 43855137609108]
  sl := ![(-388172679453023), (-291718739861680), (-355224357090532), (-296475895140903)]
  r := ![41849585210, 44661005105, 42371766502, 42966987005]
  C := ![![(-50176188103471), (-216826395114854), (-89694379416191), (-575664364702362)],
    ![(-6894257784443), (-29792160761806), (-139969299038612), (-898332070898439)],
    ![(-33428684196832), (-367159308812090), (-96140971938168), (-617039015074143)],
    ![(-10679413049414), (-46148954732707), (-125962390371232), (-1059001068259982)]]
  y0 := 153707236438411
  hy := 38021829570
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
  v0 := ![74394415674812, 45091575174406, 64883522593358, 43783823600599]
  sl := ![(-388245331564234), (-291582313566322), (-355202712478707), (-296294859290988)]
  r := ![23353789241, 24932489041, 23645774451, 23965646108]
  C := ![![(-50094624621577), (-216719351176351), (-89610941386925), (-576000398172094)],
    ![(-6884210245588), (-29782468459555), (-139796823387134), (-898584756369188)],
    ![(-33374745031860), (-367117119634544), (-96031478161510), (-617270266353386)],
    ![(-10667401065035), (-46149307535816), (-125795450326474), (-1059171719868881)]]
  y0 := 153774962822332
  hy := 29704554351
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
  v0 := ![74302219679672, 45022355948598, 64799183480271, 43713490617931]
  sl := ![(-388316917461265), (-291447789723265), (-355181444439943), (-296116372308740)]
  r := ![39671258226, 42341742678, 40161123492, 40723719557]
  C := ![![(-50014175390572), (-216613724681032), (-89528498992304), (-576332006791302)],
    ![(-6874289084673), (-29772866423106), (-139626578927598), (-898834084570818)],
    ![(-33321551420304), (-367075532820675), (-95923370332185), (-617498440652801)],
    ![(-10655535365713), (-46149620302899), (-125630708309511), (-1059340087001291)]]
  y0 := 153841798069621
  hy := 37130692938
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
  v0 := ![74210967339054, 44953889188902, 64715727860446, 43643931972510]
  sl := ![(-388387649752514), (-291314771806169), (-355160487450854), (-295939907293153)]
  r := ![22179610096, 23682541795, 22454283756, 22757757818]
  C := ![![(-49934604291165), (-216509207220555), (-89446815454926), (-576660157981519)],
    ![(-6864465598065), (-29763327971195), (-139458070516671), (-899080784116532)],
    ![(-33268946871690), (-367034425260616), (-95816335151952), (-617724204991714)],
    ![(-10643781774669), (-46149895179401), (-125467683802215), (-1059506662443464)]]
  y0 := 153907937116416
  hy := 29008353857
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
  v0 := ![74120899405800, 44886353937224, 64633375158304, 43575329203723]
  sl := ![(-388457346024525), (-291183605819740), (-355139893269428), (-295765922490901)]
  r := ![37600112815, 40133478721, 38059381431, 38589236433]
  C := ![![(-49856119283768), (-216406073519137), (-89366109315385), (-576983988405371)],
    ![(-6854765863097), (-29753879496370), (-139291742962737), (-899324207154887)],
    ![(-33217068514234), (-366993903370177), (-95710656253882), (-617946966711606)],
    ![(-10632171642480), (-46150132645397), (-125306805794794), (-1059671009494838)]]
  y0 := 153973205912594
  hy := 36260442321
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
  v0 := ![74031753782430, 44819552107696, 64551884988079, 43507480744971]
  sl := ![(-388526213205825), (-291053905258442), (-355119598521782), (-295593904463021)]
  r := ![21066114952, 22497036826, 21324584596, 21612580123]
  C := ![![(-49778490048825), (-216304022456293), (-89286148684486), (-577304442776598)],
    ![(-6845161808927), (-29744494704095), (-139127112477122), (-899565064986146)],
    ![(-33165763763085), (-366953847243569), (-95606027323292), (-618167376946650)],
    ![(-10620671516710), (-46150334572185), (-125147605037009), (-1059833609105329)]]
  y0 := 154037794825478
  hy := 28328470563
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
  v0 := ![73943765647087, 44753658415678, 64471471612983, 43440563708637]
  sl := ![(-388594073626628), (-290926007617147), (-355099653401788), (-295424300074502)]
  r := ![35649524466, 38054373058, 36079491123, 36579978867]
  C := ![![(-49701919505433), (-216203322282384), (-89207147397629), (-577620677992179)],
    ![(-6835678922797), (-29735199522884), (-138964613595434), (-899802725045434)],
    ![(-33115166393358), (-366914360624686), (-95502725563032), (-618384857033173)],
    ![(-10609312060412), (-46150501578536), (-124990500454613), (-1059994034929995)]]
  y0 := 154101533884244
  hy := 35410588203
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((153468216008997 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((154136944472447 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((153530510974567 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 153499363491782 31147482785 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((153608379681529 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 153569445328048 38934353481 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((153669214608841 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 153638797145185 30417463656 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((153745258267981 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 153707236438411 38021829570 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((153804667376683 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 153774962822332 29704554351 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((153878928762559 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 153841798069621 37130692938 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((153936945470273 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 153907937116416 29008353857 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((154009466354915 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 153973205912594 36260442321 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((154066123296041 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 154037794825478 28328470563 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 154101533884244 35410588203 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0150
#print axioms Run.R_T1a_0150.cover
