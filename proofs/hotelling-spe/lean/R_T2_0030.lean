import P_T2
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T2_0030

def b0 : BoxData 3 where
  v0 := ![278584514065252, 146957270122285, 142310945343527]
  sl := ![79050417616976, 180262697163816, (-108035352780640)]
  r := ![406372105, 427593027, 330148710]
  C := ![![78688798310815, 406844217841506, (-162597454294242)],
    ![179438078225166, 203422108920753, (-370779264001711)],
    ![41927846945533, 216779293400256, (-359990459993494)]]
  y0 := 69266054156867
  hy := 31554436205
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T2.progs 12) b0 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T2.progs 12) b0 12 0 1 = true := by decide +kernel
theorem b0_ok : checkBox (Cert.T2.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 3 where
  v0 := ![278597700964903, 146987344509989, 142292919007702]
  sl := ![79025989845066, 180250483277861, (-108053223536257)]
  r := ![97477970, 102653766, 79141582]
  C := ![![78669758423207, 406906134263168, (-162568525022885)],
    ![179437954563261, 203453067131584, (-370802760694225)],
    ![41919776522918, 216823015044171, (-359964128925468)]]
  y0 := 69313016032625
  hy := 15407439553
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T2.progs 12) b1 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T2.progs 12) b1 12 0 1 = true := by decide +kernel
theorem b1_ok : checkBox (Cert.T2.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 3 where
  v0 := ![278605405497256, 147004919027018, 142282383043921]
  sl := ![79011718008738, 180243347359697, (-108063664852597)]
  r := ![59803641, 63019600, 48526247]
  C := ![![78658634857462, 406942325379774, (-162551624919393)],
    ![179437885958701, 203471162689887, (-370816503331684)],
    ![41915061605757, 216848571923380, (-359948743313072)]]
  y0 := 69340460534328
  hy := 12037062150
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T2.progs 12) b2 = true := by decide +kernel
theorem b2_iii_1_0 : iiiRec (Cert.T2.progs 12) b2 12 0 1 = true := by decide +kernel
theorem b2_ok : checkBox (Cert.T2.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 3 where
  v0 := ![278611423695003, 147018648634368, 142274151113906]
  sl := ![79000570057269, 180237773383962, (-108071820927196)]
  r := ![36813355, 38829521, 29842181]
  C := ![![78649946283597, 406970603377369, (-162538424869166)],
    ![179437834241546, 203485301688684, (-370827245506179)],
    ![41911378812549, 216868541298391, (-359936724459063)]]
  y0 := 69361901551282
  hy := 9403954804
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T2.progs 12) b3 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T2.progs 12) b3 12 0 1 = true := by decide +kernel
theorem b3_ok : checkBox (Cert.T2.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 3 where
  v0 := ![278615351645237, 147027610474290, 142268777345856]
  sl := ![78993294085424, 180234135398040, (-108077144275678)]
  r := ![9393878, 9972813, 7556180]
  C := ![![78644275583845, 406989063724852, (-162529809963875)],
    ![179437801372496, 203494531862426, (-370834260229337)],
    ![41908975199114, 216881577855858, (-359928879639347)]]
  y0 := 69375897280892
  hy := 4591774806
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T2.progs 12) b4 = true := by decide +kernel
theorem b4_iii_1_0 : iiiRec (Cert.T2.progs 12) b4 12 0 1 = true := by decide +kernel
theorem b4_ok : checkBox (Cert.T2.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 3 where
  v0 := ![278617646970321, 147032847686268, 142265636795385]
  sl := ![78989042342486, 180232009526571, (-108080255030228)]
  r := ![6049272, 6452815, 4837708]
  C := ![![78640961925169, 406999852582810, (-162524775962320)],
    ![179437782489131, 203499926291405, (-370838360623968)],
    ![41907570655587, 216889196944939, (-359924295329585)]]
  y0 := 69384076379764
  hy := 3587324066
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T2.progs 12) b5 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T2.progs 12) b5 12 0 1 = true := by decide +kernel
theorem b5_ok : checkBox (Cert.T2.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 3 where
  v0 := ![278619440107081, 147036939215144, 142263183177437]
  sl := ![78985720838772, 180230348774714, (-108082685200361)]
  r := ![4007978, 4304371, 3178520]
  C := ![![78638373281248, 407008281705652, (-162520843428663)],
    ![179437767903466, 203504140852826, (-370841564567077)],
    ![41906473421241, 216895149630340, (-359920713940108)]]
  y0 := 69390466300756
  hy := 2802596926
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T2.progs 12) b6 = true := by decide +kernel
theorem b6_iii_1_0 : iiiRec (Cert.T2.progs 12) b6 12 0 1 = true := by decide +kernel
theorem b6_ok : checkBox (Cert.T2.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 3 where
  v0 := ![278620610545275, 147039609960469, 142261581536457]
  sl := ![78983552791481, 180229264751069, (-108084271455348)]
  r := ![1572932, 1741332, 1199218]
  C := ![![78636683603033, 407013784012175, (-162518276580416)],
    ![179437758461603, 203506892006088, (-370843656197983)],
    ![41905757226995, 216899035403838, (-359918376218961)]]
  y0 := 69394637353212
  hy := 1368455530
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T2.progs 12) b7 = true := by decide +kernel
theorem b7_iii_1_0 : iiiRec (Cert.T2.progs 12) b7 12 0 1 = true := by decide +kernel
theorem b7_ok : checkBox (Cert.T2.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 3 where
  v0 := ![278621294534020, 147041170735548, 142260645527216]
  sl := ![78982285814988, 180228631262822, (-108085198443650)]
  r := ![1275885, 1428671, 957766]
  C := ![![78635696182033, 407016999614622, (-162516776563764)],
    ![179437752972672, 203508499807311, (-370844878634478)],
    ![41905338694653, 216901306295415, (-359917010073379)]]
  y0 := 69397074914624
  hy := 1069105882
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T2.progs 12) b8 = true := by decide +kernel
theorem b8_iii_1_0 : iiiRec (Cert.T2.progs 12) b8 12 0 1 = true := by decide +kernel
theorem b8_ok : checkBox (Cert.T2.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 3 where
  v0 := ![278621828892593, 147042390087260, 142259914264412]
  sl := ![78981296004740, 180228136357698, (-108085922643771)]
  r := ![1094580, 1237831, 810390]
  C := ![![78634924772866, 407019511833126, (-162515604700623)],
    ![179437748699273, 203509755916563, (-370845833708272)],
    ![41905011722058, 216903080453622, (-359915942781247)]]
  y0 := 69398979259476
  hy := 835238970
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T2.progs 12) b9 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T2.progs 12) b9 12 0 1 = true := by decide +kernel
theorem b9_ok : checkBox (Cert.T2.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((69234499720662 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((69399814498446 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((69297608593072 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T2.box 12 b0 b0_ok y x (abs_sub_div_le 69266054156867 31554436205 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((69328423472178 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T2.box 12 b1 b1_ok y x (abs_sub_div_le 69313016032625 15407439553 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((69352497596478 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T2.box 12 b2 b2_ok y x (abs_sub_div_le 69340460534328 12037062150 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((69371305506086 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T2.box 12 b3 b3_ok y x (abs_sub_div_le 69361901551282 9403954804 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((69380489055698 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T2.box 12 b4 b4_ok y x (abs_sub_div_le 69375897280892 4591774806 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((69387663703830 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T2.box 12 b5 b5_ok y x (abs_sub_div_le 69384076379764 3587324066 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((69393268897682 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T2.box 12 b6 b6_ok y x (abs_sub_div_le 69390466300756 2802596926 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((69396005808742 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T2.box 12 b7 b7_ok y x (abs_sub_div_le 69394637353212 1368455530 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((69398144020506 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T2.box 12 b8 b8_ok y x (abs_sub_div_le 69397074914624 1069105882 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T2.box 12 b9 b9_ok y x (abs_sub_div_le 69398979259476 835238970 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T2_0030
#print axioms Run.R_T2_0030.cover
