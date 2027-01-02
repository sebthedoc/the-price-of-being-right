import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0020

def b0 : BoxData 5 where
  v0 := ![108743342650983, 76744553385994, 208574032827882, 99088814515501, 76173248524352]
  sl := ![(-303131797675801), (-372616564375432), (-498782492540601), (-345424398970205), (-376513442669299)]
  r := ![99902897, 89225365, 132776832, 85962732, 91023298]
  C := ![![436799117235270, (-283284781780193), 28113575528641, (-124784331764523), (-526184478731875)],
    ![55432299301317, (-35950454548858), 3567773082963, (-201937295087486), (-761486730262660)],
    ![47998683472519, (-31129404883676), 195769735431840, (-284696164189499), (-1483139491227870)],
    ![90277709843124, (-197310053306788), 19581323964323, (-139403347395808), (-562435451025926)],
    ![77468501905455, (-50241968884990), 4986082831840, (-192270614662245), (-988219326644810)]]
  y0 := 126567327063024
  hy := 2117582266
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
  v0 := ![108738211329925, 76738246213562, 208565589926988, 99082967446717, 76166875375298]
  sl := ![(-303152285440987), (-372598598168208), (-498776687695887), (-345427858540037), (-376497095528384)]
  r := ![144646546, 122335790, 183415166, 122072477, 125896905]
  C := ![![436816326066974, (-283291115650900), 28107750010401, (-124779808543876), (-526195146223966)],
    ![55434240461263, (-35951100928228), 3567018171987, (-201927577554394), (-761513226634729)],
    ![48001523976403, (-31130716662210), 195777478427996, (-284695289256967), (-1483245631500446)],
    ![90282665568814, (-197310409959123), 19576864120282, (-139397349228568), (-562448114645895)],
    ![77472309173084, (-50243582000022), 4985098241570, (-192260181820645), (-988237665384909)]]
  y0 := 126572091623122
  hy := 2646977832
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
  v0 := ![108731796690917, 76730362675672, 208555036439041, 99075658528385, 76158909328090]
  sl := ![(-303177895188548), (-372576141764675), (-498769432362893), (-345432183137942), (-376476663197228)]
  r := ![214554481, 174059001, 262526172, 178486553, 180375593]
  C := ![![436837839197731, (-283299033611772), 28100466836780, (-124774152741344), (-526208474143829)],
    ![55436668169424, (-35951909632868), 3566074446063, (-201915429896293), (-761546346786261)],
    ![48005075840719, (-31132357075825), 195787158157016, (-284694194716217), (-1483378322083198)],
    ![90288862800623, (-197310857389220), 19571288803620, (-139389849908548), (-562463939484869)],
    ![77477070313268, (-50245599573358), 4983867352122, (-192247139642652), (-988260584880487)]]
  y0 := 126578047323244
  hy := 3308722290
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
  v0 := ![108723777630147, 76720508921467, 208541844794975, 99066522251792, 76148952377007]
  sl := ![(-303209907436677), (-372548073378239), (-498760364326322), (-345437589097579), (-376451125275649)]
  r := ![323787103, 254867601, 386135307, 266629173, 265489950]
  C := ![![436864733877881, (-283308932034891), 28091360876192, (-124767080212346), (-526225123971273)],
    ![55439704770187, (-35952921654605), 3564894652275, (-201900244165170), (-761587746486650)],
    ![48009517599755, (-31134408671447), 195799259355808, (-284692825173418), (-1483544209133813)],
    ![90296613363050, (-197311419199402), 19564318858261, (-139380473241939), (-562483713211127)],
    ![77483024950055, (-50248123382669), 4982328503219, (-192230835161235), (-988289228109381)]]
  y0 := 126585491948396
  hy := 4135902862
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
  v0 := ![108713752613540, 76708192772620, 208525355577137, 99055101704980, 76136507137936]
  sl := ![(-303249922845328), (-372512991204573), (-498749031046003), (-345444346879467), (-376419206768378)]
  r := ![494477262, 381130851, 579295905, 404355705, 398480771]
  C := ![![436898357330960, (-283321306581385), 28079975310329, (-124758235214440), (-526245920514191)],
    ![55443503591510, (-35954188463787), 3563419696697, (-201881260192032), (-761639495349797)],
    ![48015072811658, (-31136974850867), 195814388257226, (-284691111110096), (-1483751605181913)],
    ![90306307850924, (-197312125402892), 19555605177016, (-139368748477603), (-562508418926413)],
    ![77490473263327, (-50251281022658), 4980404571244, (-192210451812002), (-988325022549550)]]
  y0 := 126594797729835
  hy := 5169878577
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
  v0 := ![108701219482394, 76692799217492, 208504744581692, 99040825707275, 76120952072928]
  sl := ![(-303299942258079), (-372469143658462), (-498734867204587), (-345452794627458), (-376379314720504)]
  r := ![761223093, 578439211, 881183258, 619576533, 606299552]
  C := ![![436940394617969, (-283336777133407), 28065738485253, (-124747172192164), (-526271891590509)],
    ![55448256914015, (-35955774758290), 3561575668399, (-201857527400462), (-761704180241026)],
    ![48022021533743, (-31140185206951), 195833303139673, (-284688965197034), (-1484010908446276)],
    ![90318435779703, (-197313014313262), 19544711122501, (-139354086382003), (-562539283189239)],
    ![77499791492930, (-50255232568545), 4977999076062, (-192184968334223), (-988369750603562)]]
  y0 := 126606429956633
  hy := 6462348221
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1b.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1b.progs 12) b5 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1b.progs 12) b5 11 0 2 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1b.progs 12) b5 11 1 2 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T1b.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1b.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 5 where
  v0 := ![108685550161596, 76673559821573, 208478981660409, 99022980219187, 76101510559751]
  sl := ![(-303362466757588), (-372414342305595), (-498717166714801), (-345463355128564), (-376329459171824)]
  r := ![1178114282, 886803815, 1353065992, 955923600, 931082648]
  C := ![![436992953675794, (-283356119020280), 28047934847347, (-124733332830765), (-526304316982241)],
    ![55454206057536, (-35957761972226), 3559270110490, (-201827857000197), (-761785034506018)],
    ![48030714789846, (-31144202262625), 195856952613122, (-284686277599898), (-1484335128519333)],
    ![90333611030569, (-197314135067179), 19531090501804, (-139335749172623), (-562577835573737)],
    ![77511451523901, (-50260179022785), 4974991299010, (-192153107285212), (-988425637234579)]]
  y0 := 126620970240130
  hy := 8077935276
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1b.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1b.progs 12) b6 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1b.progs 12) b6 11 0 2 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1b.progs 12) b6 11 1 2 = true := by decide +kernel
theorem b6_iii_1_0 : iiiRec (Cert.T1b.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1b.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 5 where
  v0 := ![108670040883318, 76654523622622, 208453488002895, 99005320084543, 76082274097380]
  sl := ![(-303424340210905), (-372360120638051), (-498699655322950), (-345473806520408), (-376280133356990)]
  r := ![727343477, 553530455, 843240496, 592255922, 580008841]
  C := ![![437044978853974, (-283375263467096), 28030308342993, (-124719626055754), (-526336362532800)],
    ![55460101419964, (-35959733236165), 3556987996091, (-201798490846378), (-761865044525013)],
    ![48039325532638, (-31148181968111), 195880362161665, (-284683612308684), (-1484656070889261)],
    ![90348644982085, (-197315254661094), 19517608422334, (-139317592491522), (-562615955799752)],
    ![77523003485124, (-50265081628355), 4972013857844, (-192121570795735), (-988480916071921)]]
  y0 := 126635359062340
  hy := 6310886934
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T1b.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T1b.progs 12) b7 = true := by decide +kernel
theorem b7_iii_2_0 : iiiRec (Cert.T1b.progs 12) b7 11 0 2 = true := by decide +kernel
theorem b7_iii_2_1 : iiiRec (Cert.T1b.progs 12) b7 11 1 2 = true := by decide +kernel
theorem b7_iii_1_0 : iiiRec (Cert.T1b.progs 12) b7 12 0 1 = true := iiiRec_node _ _ _ _ _ b7_iii_2_0 b7_iii_2_1
theorem b7_ok : checkBox (Cert.T1b.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 5 where
  v0 := ![108654732573706, 76635740617067, 208428330665708, 98987891796301, 76063293218057]
  sl := ![(-303485399779307), (-372306621032529), (-498682378946448), (-345484121271082), (-376231466715246)]
  r := ![1125086850, 847755240, 1293580541, 913142712, 889881506]
  C := ![![437096332756948, (-283394159945223), 28012905650630, (-124706088349129), (-526367945381250)],
    ![55465927193977, (-35961683191381), 3554735349778, (-201769506393080), (-761943999825197)],
    ![48047830816367, (-31152113689698), 195903469957196, (-284680976542664), (-1484972887517388)],
    ![90363497476015, (-197316369773807), 19504300479822, (-139299664495016), (-562653544624464)],
    ![77534416500145, (-50269927208746), 4969074621138, (-192090442119484), (-988535442543924)]]
  y0 := 126649558557941
  hy := 7888608667
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1b.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1b.progs 12) b8 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1b.progs 12) b8 11 0 2 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1b.progs 12) b8 11 1 2 = true := by decide +kernel
theorem b8_iii_1_0 : iiiRec (Cert.T1b.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1b.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 5 where
  v0 := ![108635592855074, 76612265655072, 208396885219637, 98966105704228, 76039570570934]
  sl := ![(-303561724566820), (-372239758566098), (-498660789907015), (-345497015939818), (-376170647593668)]
  r := ![1746763721, 1307638717, 1997613845, 1414666640, 1374206060]
  C := ![![437160543658357, (-283417786026634), 27991140946700, (-124689150457248), (-526407366573001)],
    ![55473220555952, (-35964127096571), 3551918758163, (-201733269272887), (-762042691232010)],
    ![48058473370322, (-31157034457989), 195932363460914, (-284677674096597), (-1485369044157226)],
    ![90382085939636, (-197317777978255), 19487660997253, (-139277240232011), (-562700488990733)],
    ![77548700997835, (-50275994631446), 4965399213979, (-192051521305590), (-988603565683803)]]
  y0 := 126667307927441
  hy := 9860760833
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((126565209480758 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((126677168688274 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((126569444645290 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 126567327063024 2117582266 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((126574738600954 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 126572091623122 2646977832 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((126581356045534 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 126578047323244 3308722290 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((126589627851258 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 126585491948396 4135902862 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((126599967608412 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 126594797729835 5169878577 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((126612892304854 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 126606429956633 6462348221 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((126629048175406 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 126620970240130 8077935276 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((126641669949274 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 126635359062340 6310886934 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((126657447166608 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 126649558557941 7888608667 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 126667307927441 9860760833 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0020
#print axioms Run.R_T1b_0020.cover
