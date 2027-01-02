import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0040

def b0 : BoxData 4 where
  v0 := ![86102609725247, 54271533059548, 75782439714945, 53199227084381]
  sl := ![(-378157036215860), (-309912922998426), (-358787536288132), (-320789391790461)]
  r := ![50295353045, 53331636602, 51397833133, 52061591101]
  C := ![![(-60793433923339), (-230389738643510), (-99346653556711), (-533273936908690)],
    ![(-8104007794200), (-30711873259623), (-161359208946299), (-866145537173475)],
    ![(-40544408144266), (-372916360065248), (-109452699003264), (-587521266324619)],
    ![(-12092946831243), (-45828812094957), (-146984497471112), (-1037062170121956)]]
  y0 := 145178079182369
  hy := 44841548866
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
  v0 := ![85995285897924, 54183614919687, 75680632710172, 53108231345566]
  sl := ![(-378258505628367), (-309731895593427), (-358745635394495), (-320546280402432)]
  r := ![28047387718, 29754573078, 28664176255, 29019795703]
  C := ![![(-60690696805620), (-230261825327254), (-99264348102131), (-533672023633957)],
    ![(-8093247607389), (-30705957667145), (-161162134043523), (-866451287421762)],
    ![(-40474477383638), (-372857752058284), (-109332746500301), (-587802460700604)],
    ![(-12080631006258), (-45834177114744), (-146787789254136), (-1037273009447116)]]
  y0 := 145257953191286
  hy := 35032460051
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
  v0 := ![85889346017364, 54096903926771, 75580176903397, 53018500506865]
  sl := ![(-378358503004245), (-309553472578791), (-358704459287180), (-320306682048816)]
  r := ![47668931803, 50555255281, 48705502978, 49333844325]
  C := ![![(-60589375761057), (-230135615039779), (-99182971589189), (-534064842873473)],
    ![(-8082617747312), (-30700072133846), (-160967588336099), (-866752915293894)],
    ![(-40405534521787), (-372800014799918), (-109214278581619), (-588079844711870)],
    ![(-12068460423043), (-45839431866624), (-146593663177190), (-1037480949947741)]]
  y0 := 145336776226400
  hy := 43790575063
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
  v0 := ![85784482129053, 54011145330024, 75480778838978, 52929770373125]
  sl := ![(-378457324709411), (-309377124944343), (-358663881295925), (-320069885946477)]
  r := ![26612036595, 28230007230, 27191879862, 27524787328]
  C := ![![(-60489172893723), (-230010738839809), (-99102292249613), (-534453541666829)],
    ![(-8072087618125), (-30694201097553), (-160775006782150), (-867051304623719)],
    ![(-40337375863818), (-372742975969527), (-109096953236240), (-588354231961735)],
    ![(-12056400158494), (-45844592933610), (-146401553359564), (-1037686603268361)]]
  y0 := 145414778188230
  hy := 34211386767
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
  v0 := ![85680971199511, 53926563015832, 75382699645167, 52842272031343]
  sl := ![(-378554715281266), (-309203308405744), (-358624001817731), (-319836503630224)]
  r := ![45161119353, 47896302443, 46134526223, 46724216107]
  C := ![![(-60390349584530), (-229887524548650), (-99022527830317), (-534837098392406)],
    ![(-8061685328310), (-30688361577065), (-160584898492065), (-867345674130934)],
    ![(-40270178239908), (-372686781868093), (-108981082636432), (-588624904797542)],
    ![(-12044482511615), (-45849647967162), (-146211965660173), (-1037889433200960)]]
  y0 := 145491753808455
  hy := 42764233458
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
  v0 := ![85578512307288, 53842908533383, 75285652823937, 52755747920961]
  sl := ![(-378650963277017), (-309031507855885), (-358584698307924), (-319605843078591)]
  r := ![25270725765, 26811940226, 25817253676, 26133513833]
  C := ![![(-60292615343128), (-229765612014794), (-98943450994464), (-535216632986672)],
    ![(-8051380926845), (-30682538080205), (-160396711244162), (-867636886235540)],
    ![(-40203743187590), (-372631264896521), (-108866332163794), (-588892656974080)],
    ![(-12032673273373), (-45854612925591), (-146024347409747), (-1038090036174847)]]
  y0 := 145567927599301
  hy := 33409557388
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
  v0 := ![85477376039999, 53760400320706, 75189893341060, 52670423443366]
  sl := ![(-378745819806235), (-308862167497570), (-358546068143290), (-319378500292912)]
  r := ![42810879261, 45410920310, 43726557682, 44284729872]
  C := ![![(-60196225171055), (-229645321309974), (-98865275008650), (-535591147860117)],
    ![(-8041201909690), (-30676747437596), (-160210942466165), (-867924178309290)],
    ![(-40138243138928), (-372576567564394), (-108753007037103), (-589156788034478)],
    ![(-12021004058943), (-45859475934578), (-145839192622897), (-1038287888973536)]]
  y0 := 145643099103424
  hy := 41761946735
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
  v0 := ![85377268353520, 53678796063093, 75095141488626, 52586047495258]
  sl := ![(-378839565838375), (-308694785720098), (-358507992748109), (-319153801463675)]
  r := ![23998951045, 25467145100, 24514213318, 24814728975]
  C := ![![(-60100895788658), (-229526300857712), (-98787776911918), (-535961736495760)],
    ![(-8031118958885), (-30670974237443), (-160027052477634), (-868208391901399)],
    ![(-40073484716591), (-372522526845538), (-108640779889360), (-589418072396467)],
    ![(-12009441360988), (-45864252350719), (-145655961536256), (-1038483573219928)]]
  y0 := 145717487571045
  hy := 32626520886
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
  v0 := ![85278453600646, 53598308887485, 75001646216538, 52502839938551]
  sl := ![(-378931958874916), (-308529795525314), (-358470566582910), (-318932327482374)]
  r := ![40587291250, 43059091512, 41448922993, 41977385400]
  C := ![![(-60006875979652), (-229408863165160), (-98711165566160), (-536327424767711)],
    ![(-8021158969894), (-30665235116961), (-159845527285416), (-868488782580172)],
    ![(-40009636070153), (-372469281565310), (-108529949131226), (-589675826375571)],
    ![(-11998016123420), (-45868930754608), (-145475136596855), (-1038676578361623)]]
  y0 := 145790897243038
  hy := 40783151107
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
  v0 := ![85180644462029, 53518702456081, 74909134443694, 52420555955139]
  sl := ![(-379023272511701), (-308366708406354), (-358433674891182), (-318713422220631)]
  r := ![22793041875, 24191746930, 23278958910, 23564557151]
  C := ![![(-59913889485898), (-229292665021766), (-98635222329657), (-536689280338979)],
    ![(-8011293246196), (-30659514754478), (-159665839476751), (-868766171551799)],
    ![(-39946508764996), (-372416673127595), (-108420194507502), (-589930805549039)],
    ![(-11986695528368), (-45873525923416), (-145296190648527), (-1038867471611069)]]
  y0 := 145863542230946
  hy := 31861836801
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((145133237633503 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((145895404067747 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((145222920731235 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 145178079182369 44841548866 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((145292985651337 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 145257953191286 35032460051 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((145380566801463 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 145336776226400 43790575063 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((145448989574997 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 145414778188230 34211386767 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((145534518041913 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 145491753808455 42764233458 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((145601337156689 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 145567927599301 33409557388 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((145684861050159 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 145643099103424 41761946735 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((145750114091931 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 145717487571045 32626520886 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((145831680394145 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 145790897243038 40783151107 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 145863542230946 31861836801 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0040
#print axioms Run.R_T1a_0040.cover
