import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0080

def b0 : BoxData 4 where
  v0 := ![81839927107180, 50835709404661, 71767849331274, 49654932151920]
  sl := ![(-382059102423349), (-302924650027711), (-357262080471169), (-311418014302312)]
  r := ![68362064817, 72611530401, 69608639657, 70643074668]
  C := ![![(-56782483867518), (-225349311918668), (-95975788142793), (-548985054751421)],
    ![(-7670188326206), (-30440226349201), (-153522862053765), (-878156444048017)],
    ![(-37831494308601), (-370673854697543), (-104641638704973), (-598554040194578)],
    ![(-11593048477717), (-46008651252183), (-139207310182278), (-1045304479767827)]]
  y0 := 148334497148941
  hy := 44647942958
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
  v0 := ![81731965004511, 50750144061287, 71666911931580, 49566975282066]
  sl := ![(-382154522170650), (-302752760577963), (-357226980442551), (-311187917845338)]
  r := ![29790889635, 31682323190, 30336347556, 30734311727]
  C := ![![(-56682697341291), (-225222666370571), (-95887751689238), (-549380446673970)],
    ![(-7659034611228), (-30432359042109), (-153324164335474), (-878457325410305)],
    ![(-37764426077950), (-370619200570489), (-104518593221217), (-598830094751838)],
    ![(-11580099985266), (-46012295071562), (-139011281495511), (-1045509976655656)]]
  y0 := 148414026297334
  hy := 34881205435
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
  v0 := ![81625397045138, 50665752162844, 71567312356329, 49480239435256]
  sl := ![(-382248544692691), (-302583324762537), (-357192496970548), (-310961128218359)]
  r := ![64121739442, 68120111961, 65279145275, 66245120127]
  C := ![![(-56584284039483), (-225097702959354), (-95800725636593), (-549770617110050)],
    ![(-7648017201536), (-30424545145047), (-153128022177871), (-878754171120950)],
    ![(-37698299726719), (-370565349778875), (-104397081255772), (-599102432733044)],
    ![(-11567304775871), (-46015846602610), (-138817829746291), (-1045712674401334)]]
  y0 := 148492509009562
  hy := 43601506793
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
  v0 := ![81519913380101, 50582285828372, 71468759720956, 49394469299499]
  sl := ![(-382341449093099), (-302415840924027), (-357158523582620), (-310736973305265)]
  r := ![28285002180, 30086263236, 28798431001, 29176272597]
  C := ![![(-56486954718363), (-224974056573102), (-95714461508826), (-550156704960732)],
    ![(-7637104358178), (-30416763596087), (-152933865685040), (-879047850197957)],
    ![(-37632920112224), (-370512141954954), (-104276751592200), (-599371852023459)],
    ![(-11554626135148), (-46019317677337), (-138626390862811), (-1045913168230666)]]
  y0 := 148570174193536
  hy := 34063677181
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
  v0 := ![81415792545883, 50499963014691, 71371513000519, 49309888315878]
  sl := ![(-382432995641784), (-302250742560894), (-357125143955189), (-310516032646493)]
  r := ![48196424468, 51249309570, 49060118943, 49728173098]
  C := ![![(-56390963362355), (-224852051982317), (-95629191526374), (-550537695074818)],
    ![(-7626325183511), (-30409036561016), (-152742207920298), (-879337592913647)],
    ![(-37568457078114), (-370459713916197), (-104157923991965), (-599637647072442)],
    ![(-11542098018090), (-46022700603146), (-138437468785821), (-1046110934418613)]]
  y0 := 148646817467193
  hy := 42579596476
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
  v0 := ![81312731782391, 50418541961279, 71275288194867, 49226247572781]
  sl := ![(-382523456008475), (-302087541075969), (-357092255146691), (-310297651749968)]
  r := ![26857431947, 28572945978, 27340856005, 27699678356]
  C := ![![(-56296027901445), (-224731332743171), (-95544672076864), (-550914699512890)],
    ![(-7615648613481), (-30401343157061), (-152552491956198), (-879624247371747)],
    ![(-37504720455439), (-370407909629472), (-104040254903795), (-599900596460871)],
    ![(-11529684462146), (-46026006662893), (-138250512639503), (-1046306553558379)]]
  y0 := 148722662373415
  hy := 33265309746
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
  v0 := ![81211003202816, 50338235325885, 71180338174403, 49143765019792]
  sl := ![(-382612596687338), (-301926659094995), (-357059938281580), (-310082395508963)]
  r := ![45656904735, 48549220377, 46467024223, 47093812200]
  C := ![![(-56202396127028), (-224612215959956), (-95461130538181), (-551286726965441)],
    ![(-7605103109242), (-30393705245414), (-152365219062644), (-879907062140041)],
    ![(-37441875882786), (-370356862397679), (-103924056928211), (-600160011451037)],
    ![(-11517418698134), (-46029228541776), (-138066014553117), (-1046499514512855)]]
  y0 := 148797509320343
  hy := 41581637182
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
  v0 := ![81110310978372, 50258807309757, 71086385658286, 49062197975187]
  sl := ![(-382700682127620), (-301767620704355), (-357028093812337), (-309869626544137)]
  r := ![25482210650, 27107435675, 25936203741, 26271858413]
  C := ![![(-56109792955175), (-224494353647230), (-95378328093778), (-551654863292135)],
    ![(-7594658269285), (-30386102131881), (-152179844996294), (-880186864931271)],
    ![(-37379738027079), (-370306420388863), (-103808994028332), (-600416651808864)],
    ![(-11505265502608), (-46032376997207), (-137883436539985), (-1046690383627297)]]
  y0 := 148871576611573
  hy := 32485654048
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
  v0 := ![81010920944423, 50180465404824, 70993677557147, 48981759037894]
  sl := ![(-382787484874639), (-301610837948116), (-356996800400769), (-309659895497767)]
  r := ![43277577308, 46025816848, 44038853943, 44631602630]
  C := ![![(-56018460140713), (-224378055425392), (-95296487364203), (-552018140463120)],
    ![(-7584341926450), (-30378555370203), (-151996859498914), (-880462922165823)],
    ![(-37318468431426), (-370256713489221), (-103695371795472), (-600669845200092)],
    ![(-11493257395730), (-46035445074351), (-137703259194472), (-1046878662040081)]]
  y0 := 148944669333181
  hy := 40607067560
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
  v0 := ![80912544049189, 50102979619928, 70901943148445, 48902211590628]
  sl := ![(-382873262363899), (-301455847232367), (-356965961762625), (-309452581609328)]
  r := ![24198763537, 25746311071, 24626388241, 24944967888]
  C := ![![(-55928129403570), (-224262981563033), (-95215374260223), (-552377618760956)],
    ![(-7574124329544), (-30371044463436), (-151815730732535), (-880736041674364)],
    ![(-37257886465197), (-370207593939550), (-103582861558362), (-600920333051259)],
    ![(-11481359880541), (-46038443027990), (-137524957119165), (-1047064902221469)]]
  y0 := 149017000672272
  hy := 31724271531
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((148289849205983 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((149048724943803 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((148379145091899 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 148334497148941 44647942958 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((148448907502769 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 148414026297334 34881205435 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((148536110516355 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 148492509009562 43601506793 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((148604237870717 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 148570174193536 34063677181 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((148689397063669 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 148646817467193 42579596476 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((148755927683161 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 148722662373415 33265309746 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((148839090957525 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 148797509320343 41581637182 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((148904062265621 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 148871576611573 32485654048 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((148985276400741 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 148944669333181 40607067560 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 149017000672272 31724271531 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0080
#print axioms Run.R_T1a_0080.cover
