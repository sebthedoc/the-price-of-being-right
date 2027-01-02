import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0050

def b0 : BoxData 4 where
  v0 := ![85084099196616, 53440184718325, 74817849247182, 52339410009540]
  sl := ![(-379113270467230), (-308205946466490), (-358397409317016), (-318497651870764)]
  r := ![38483263036, 40833343315, 39294275976, 39794716333]
  C := ![![(-59822179030463), (-229178011550570), (-98560151734833), (-537046351992471)],
    ![(-8001548094615), (-30653829589128), (-159488463893841), (-869039832137347)],
    ![(-39884266780487), (-372364836777230), (-108311807763567), (-590182342592475)],
    ![(-11975509860918), (-45878026874144), (-145119594841022), (-1039055754761484)]]
  y0 := 145935231363748
  hy := 39827296001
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
  v0 := ![84963385404976, 53342095087386, 74703755711252, 52238054804951]
  sl := ![(-379225608231556), (-308005243665745), (-358352273399584), (-318228293615471)]
  r := ![87479274426, 92729087851, 89308688325, 90626446560]
  C := ![![(-59707614235242), (-229034716581293), (-98466136764058), (-537492660213232)],
    ![(-7989353762138), (-30646667062758), (-159266671787251), (-869381798814358)],
    ![(-39806540472454), (-372300152472134), (-108176218028623), (-590496642915260)],
    ![(-11961508161510), (-45883605746873), (-144898844034172), (-1039290972158989)]]
  y0 := 146024842779750
  hy := 49784120001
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
  v0 := ![84843893868912, 53245090081973, 74590864761724, 52137839741202]
  sl := ![(-379336600952818), (-307806903579281), (-358307821506104), (-317962128022580)]
  r := ![36523142647, 38760848540, 37285788687, 37760596452]
  C := ![![(-59594322844189), (-228892938037721), (-98372907974030), (-537934285462990)],
    ![(-7977272369297), (-30639517708920), (-159047110731012), (-869720084808582)],
    ![(-39729706855873), (-372236263006052), (-108041924671428), (-590807537818382)],
    ![(-11947630836008), (-45889074564939), (-144680386233146), (-1039523591007517)]]
  y0 := 146113520743501
  hy := 38893843750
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
  v0 := ![84725940335717, 53149422675571, 74479472916206, 52039025444969]
  sl := ![(-379445962513046), (-307611437532797), (-358264162459074), (-317699840722285)]
  r := ![81909796113, 86841983246, 83604741220, 84832604723]
  C := ![![(-59482600036425), (-228753048026525), (-98280717693071), (-538370067139501)],
    ![(-7965336225691), (-30632402401158), (-158830361478987), (-870053804860062)],
    ![(-39653964907695), (-372173331704776), (-107909285462544), (-591114214701566)],
    ![(-11933915140117), (-45894420578790), (-144464796692718), (-1039753005405867)]]
  y0 := 146201031891938
  hy := 48617304687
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
  v0 := ![84609182039644, 53054811589429, 74369254733431, 51941320683621]
  sl := ![(-379554017731835), (-307418265074446), (-358221160968517), (-317440652280756)]
  r := ![34665368258, 36796366181, 35382695737, 35833487676]
  C := ![![(-59372117068825), (-228614637570921), (-98189303862528), (-538801277789306)],
    ![(-7953511022604), (-30625302408218), (-158615794735020), (-870383937138904)],
    ![(-39579090581640), (-372111170345826), (-107777917796109), (-591417573418363)],
    ![(-11920321792078), (-45899660998541), (-144251446960549), (-1039979890547055)]]
  y0 := 146287631465911
  hy := 37982269286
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
  v0 := ![84493927470444, 52961503612088, 74260499729838, 51844979632697]
  sl := ![(-379660487963110), (-307227884519006), (-358178922473459), (-317185230761793)]
  r := ![76731996282, 81371624827, 78306795090, 79451970462]
  C := ![![(-59263161880835), (-228478069977595), (-98098913694187), (-539226784107806)],
    ![(-7941828370995), (-30618238391447), (-158403977956643), (-870709617536836)],
    ![(-39505277876490), (-372049937983256), (-107648171514076), (-591716820856712)],
    ![(-11906887269723), (-45904783620848), (-144040898817854), (-1040203655230781)]]
  y0 := 146373091571804
  hy := 47477836607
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
  v0 := ![84379841671109, 52869224458501, 74152890186437, 51749718424323]
  sl := ![(-379765689340047), (-307039730819075), (-358137316249224), (-316932817529995)]
  r := ![32905054316, 34934339245, 33579988311, 34007838358]
  C := ![![(-59155413948574), (-228342946021360), (-98009290047419), (-539647828566374)],
    ![(-7930254677512), (-30611191688000), (-158194296084669), (-871031800479059)],
    ![(-39432308545719), (-371989451617549), (-107519672224954), (-592012834867920)],
    ![(-11893573081248), (-45909804949612), (-143832538486410), (-1040424957796150)]]
  y0 := 146457661468259
  hy := 37092059848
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
  v0 := ![84267226037018, 52778214889438, 74046708785281, 51655784950518]
  sl := ![(-379869350479138), (-306854289636024), (-358096444472546), (-316684063569428)]
  r := ![71922160345, 76285627895, 73383639075, 74452227231]
  C := ![![(-59049154156733), (-228209620419108), (-97920675099716), (-540063304512235)],
    ![(-7918820867805), (-30604182739214), (-157987303576707), (-871349642490988)],
    ![(-39360371742241), (-371929866153729), (-107392762005715), (-592304841346734)],
    ![(-11880414940265), (-45914713303817), (-143626914588828), (-1040643221371435)]]
  y0 := 146541118602917
  hy := 46365074810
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
  v0 := ![84155753248049, 52688207429783, 73941645343288, 51562902508798]
  sl := ![(-379971779077632), (-306671010867477), (-358056180803765), (-316438230421476)]
  r := ![31236677430, 33169199680, 31871905557, 32278051817]
  C := ![![(-58944069982044), (-228077703458325), (-97832816572494), (-540474425063740)],
    ![(-7907494051325), (-30597192964210), (-157782399303112), (-871664074859139)],
    ![(-39289254853453), (-371871003646941), (-107267074525815), (-592593696713715)],
    ![(-11867375131928), (-45919524508456), (-143423427681855), (-1040859087899810)]]
  y0 := 146623706392422
  hy := 36222714695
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
  v0 := ![84045717764895, 52599436965437, 73837975870854, 51471312870552]
  sl := ![(-380072710811648), (-306490367867751), (-358016624273488), (-316195952461868)]
  r := ![67447260252, 71552845795, 68804576830, 69802316567]
  C := ![![(-58840435434298), (-227947541471166), (-97745951691061), (-540880109589636)],
    ![(-7896304481597), (-30590242577279), (-157580125011778), (-871974274238030)],
    ![(-39219142314801), (-371813014971821), (-107142944258138), (-592878645401716)],
    ![(-11854488619186), (-45924227382012), (-143222613537139), (-1041071994476126)]]
  y0 := 146705207500485
  hy := 45278393368
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((145895404067747 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((146750485893853 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((145975058659749 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 145935231363748 39827296001 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((146074626899751 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 146024842779750 49784120001 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((146152414587251 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 146113520743501 38893843750 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((146249649196625 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 146201031891938 48617304687 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((146325613735197 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 146287631465911 37982269286 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((146420569408411 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 146373091571804 47477836607 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((146494753528107 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 146457661468259 37092059848 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((146587483677727 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 146541118602917 46365074810 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((146659929107117 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 146623706392422 36222714695 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 146705207500485 45278393368 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0050
#print axioms Run.R_T1a_0050.cover
