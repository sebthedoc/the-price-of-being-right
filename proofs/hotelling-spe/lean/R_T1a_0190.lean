import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0190

def b0 : BoxData 4 where
  v0 := ![71027609239130, 42592295898445, 61816558280572, 41250620791095]
  sl := ![(-390779850782994), (-286751286106954), (-354485324756434), (-289901221199382)]
  r := ![27586118482, 29489952045, 27860809568, 28243073608]
  C := ![![(-47192277668607), (-212880064813457), (-86544962268049), (-588070120359796)],
    ![(-6519562332053), (-29409151674110), (-133575625585127), (-907641902618068)],
    ![(-31460783954577), (-365632430527662), (-92061766334358), (-625556619241471)],
    ![(-10228071518460), (-46137898726912), (-119799789144040), (-1065278156320563)]]
  y0 := 156207854384300
  hy := 31013001779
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
  v0 := ![70930723940270, 42521225557379, 61728681690144, 41178774979215]
  sl := ![(-390850360519005), (-286614636909329), (-354466415118890), (-289720887759686)]
  r := ![60711763347, 64824142093, 61304821375, 62249972591]
  C := ![![(-47109821586306), (-212770117872974), (-86455067841797), (-588416286023879)],
    ![(-6509004191461), (-29397725196552), (-133396472619870), (-907901167012012)],
    ![(-31406550462380), (-365590699331072), (-91946881026112), (-625793763112493)],
    ![(-10215250403797), (-46136876755858), (-119627866034714), (-1065452697268183)]]
  y0 := 156277633638302
  hy := 38766252223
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
  v0 := ![70834830670591, 42450928868669, 61641725084820, 41107721550865]
  sl := ![(-390920014651305), (-286479511323886), (-354447790659947), (-289542594659758)]
  r := ![26190715673, 28002115496, 26448272112, 26810405108]
  C := ![![(-47028267454801), (-212661325491746), (-86366003164009), (-588758846468433)],
    ![(-6498550982154), (-29386378457782), (-133219147010054), (-908157706131216)],
    ![(-31352917341095), (-365549447855666), (-91833137007711), (-626028412007938)],
    ![(-10202550997900), (-46135827153229), (-119457736475419), (-1065625391399579)]]
  y0 := 156346686025073
  hy := 30286134548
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
  v0 := ![70740182416827, 42381589622615, 61555917114158, 41037645896867]
  sl := ![(-390988634062342), (-286346261036913), (-354429497023620), (-289366804963164)]
  r := ![56930093130, 60795459746, 57477731742, 58359235245]
  C := ![![(-46947828355705), (-212553973637255), (-86278006442733), (-589096900301841)],
    ![(-6488230423979), (-29375142723154), (-133044116822718), (-908410845997946)],
    ![(-31300024411615), (-365508782936506), (-91720835637109), (-626259949605808)],
    ![(-10190007159911), (-46134754025701), (-119289848108495), (-1065795785601706)]]
  y0 := 156414829827806
  hy := 37857668185
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_iii_4_0 : iiiRec (Cert.T1a.progs 12) b3 10 0 4 = true := by decide +kernel
theorem b3_iii_4_1 : iiiRec (Cert.T1a.progs 12) b3 10 1 4 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1a.progs 12) b3 11 0 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_0 b3_iii_4_1
theorem b3_iii_4_2 : iiiRec (Cert.T1a.progs 12) b3 10 2 4 = true := by decide +kernel
theorem b3_iii_4_3 : iiiRec (Cert.T1a.progs 12) b3 10 3 4 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1a.progs 12) b3 11 1 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_2 b3_iii_4_3
theorem b3_iii_1_0 : iiiRec (Cert.T1a.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1a.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 4 where
  v0 := ![70646503742504, 42313004405953, 61471007326312, 40968342074354]
  sl := ![(-391056422988946), (-286214493596971), (-354411477570785), (-289192999973924)]
  r := ![24867535192, 26591284075, 25109066830, 25452404056]
  C := ![![(-46868268174565), (-212447748879140), (-86190824762466), (-589431433590503)],
    ![(-6478012620670), (-29363986596351), (-132870872940691), (-908661326025027)],
    ![(-31247716116012), (-365468584290126), (-91609651352571), (-626489052358930)],
    ![(-10177582732900), (-46133655559504), (-119123711192519), (-1065964378157344)]]
  y0 := 156482263799260
  hy := 29576303269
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
  v0 := ![70554041774416, 42245352563086, 61387218995014, 40899990947365]
  sl := ![(-391123207037058), (-286084552069123), (-354393776532951), (-289021631267822)]
  r := ![53409951420, 57045268205, 53916660496, 54739139746]
  C := ![![(-46789794818609), (-212342930443887), (-86104691193024), (-589761566052617)],
    ![(-6467924659941), (-29352940774941), (-132699872619118), (-908908488103075)],
    ![(-31196128856634), (-365428956073810), (-91499878674607), (-626715118457243)],
    ![(-10165310830296), (-46132535928959), (-118959762863203), (-1066130726653002)]]
  y0 := 156548810481615
  hy := 36970379086
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_iii_4_0 : iiiRec (Cert.T1a.progs 12) b5 10 0 4 = true := by decide +kernel
theorem b5_iii_4_1 : iiiRec (Cert.T1a.progs 12) b5 10 1 4 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1a.progs 12) b5 11 0 2 = true := iiiRec_node _ _ _ _ _ b5_iii_4_0 b5_iii_4_1
theorem b5_iii_4_2 : iiiRec (Cert.T1a.progs 12) b5 10 2 4 = true := by decide +kernel
theorem b5_iii_4_3 : iiiRec (Cert.T1a.progs 12) b5 10 3 4 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1a.progs 12) b5 11 1 2 = true := iiiRec_node _ _ _ _ _ b5_iii_4_2 b5_iii_4_3
theorem b5_iii_1_0 : iiiRec (Cert.T1a.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1a.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 4 where
  v0 := ![70462527421478, 42178435658971, 61304307569262, 40832391678534]
  sl := ![(-391189184909095), (-285956053862484), (-354376339174269), (-288852193358005)]
  r := ![23613230958, 25253549712, 23839851295, 24165271955]
  C := ![![(-46712177977991), (-212239212305768), (-86019358074288), (-590088260637020)],
    ![(-6457937311655), (-29341974351774), (-132530618425799), (-909153054135666)],
    ![(-31145110949851), (-365389781118092), (-91391199318007), (-626938808314754)],
    ![(-10153156066752), (-46131393124940), (-118797524871338), (-1066295317480673)]]
  y0 := 156614663969361
  hy := 28883108660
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
  v0 := ![70372202084503, 42112428702825, 61222491073833, 40765720719814]
  sl := ![(-391254186799923), (-285829333642309), (-354359208364037), (-288685126633153)]
  r := ![40218542148, 42996127181, 40596086550, 41168798723]
  C := ![![(-46635620515192), (-212136867109941), (-85935053437338), (-590410657677263)],
    ![(-6448077045182), (-29331117462087), (-132363557049798), (-909394381505304)],
    ![(-31094795466411), (-365351160973828), (-91283901115303), (-627159534288666)],
    ![(-10141150825083), (-46130231380145), (-118637424092842), (-1066457718670378)]]
  y0 := 156679650963846
  hy := 36103885825
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_iii_4_0 : iiiRec (Cert.T1a.progs 12) b7 10 0 4 = true := by decide +kernel
theorem b7_iii_4_1 : iiiRec (Cert.T1a.progs 12) b7 10 1 4 = true := by decide +kernel
theorem b7_iii_2_0 : iiiRec (Cert.T1a.progs 12) b7 11 0 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_0 b7_iii_4_1
theorem b7_iii_4_2 : iiiRec (Cert.T1a.progs 12) b7 10 2 4 = true := by decide +kernel
theorem b7_iii_4_3 : iiiRec (Cert.T1a.progs 12) b7 10 3 4 = true := by decide +kernel
theorem b7_iii_2_1 : iiiRec (Cert.T1a.progs 12) b7 11 1 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_2 b7_iii_4_3
theorem b7_iii_1_0 : iiiRec (Cert.T1a.progs 12) b7 12 0 1 = true := iiiRec_node _ _ _ _ _ b7_iii_2_0 b7_iii_2_1
theorem b7_ok : checkBox (Cert.T1a.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 4 where
  v0 := ![70282802874586, 42047138111023, 61141530718522, 40699782206186]
  sl := ![(-391318406040519), (-285704018411009), (-354342331194705), (-288519938451096)]
  r := ![22423911626, 23984965398, 22636615772, 22945132002]
  C := ![![(-46559897776116), (-212035596058950), (-85851534786299), (-590729697548377)],
    ![(-6438315282951), (-29320339688038), (-132198202482216), (-909633175028822)],
    ![(-31045034494547), (-365312981496874), (-91177672904779), (-627377941143113)],
    ![(-10129260477227), (-46129048505494), (-118478993501156), (-1066618405016804)]]
  y0 := 156743961010471
  hy := 28206160800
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
  v0 := ![70194565597542, 41982734665404, 61061639403003, 40634748289114]
  sl := ![(-391381677284331), (-285580434649234), (-354325749221586), (-288357058305446)]
  r := ![38124336191, 40762107671, 38477793602, 39018866227]
  C := ![![(-46485207704709), (-211935665372485), (-85769025211676), (-591044540716404)],
    ![(-6428677889519), (-29309670608238), (-132034991086461), (-909868807213263)],
    ![(-30995957857983), (-365275341700900), (-91072795977470), (-627593455066279)],
    ![(-10117516690255), (-46127848783372), (-118322649953439), (-1066776954743798)]]
  y0 := 156807424872271
  hy := 35257701000
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_4_0 : iiiRec (Cert.T1a.progs 12) b9 10 0 4 = true := by decide +kernel
theorem b9_iii_4_1 : iiiRec (Cert.T1a.progs 12) b9 10 1 4 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_0 b9_iii_4_1
theorem b9_iii_4_2 : iiiRec (Cert.T1a.progs 12) b9 10 2 4 = true := by decide +kernel
theorem b9_iii_4_3 : iiiRec (Cert.T1a.progs 12) b9 10 3 4 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_2 b9_iii_4_3
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((156176841382521 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((156842682573271 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((156238867386079 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 156207854384300 31013001779 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((156316399890525 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 156277633638302 38766252223 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((156376972159621 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 156346686025073 30286134548 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((156452687495991 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 156414829827806 37857668185 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((156511840102529 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 156482263799260 29576303269 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((156585780860701 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 156548810481615 36970379086 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((156643547078021 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 156614663969361 28883108660 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((156715754849671 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 156679650963846 36103885825 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((156772167171271 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 156743961010471 28206160800 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 156807424872271 35257701000 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0190
#print axioms Run.R_T1a_0190.cover
