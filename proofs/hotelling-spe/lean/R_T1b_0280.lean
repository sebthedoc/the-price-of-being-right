import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0280

def b0 : BoxData 5 where
  v0 := ![87586719107826, 55495618591258, 178146634664187, 77194543519334, 54467543096760]
  sl := ![(-375910387460860), (-312715010497296), (-480946305663647), (-358946294356193), (-324029047117642)]
  r := ![24652797125, 19767540746, 35760590540, 19849297476, 19955134915]
  C := ![![507663809937733, (-307537380105417), 629335422740, (-100712092043761), (-530080701521949)],
    ![67329206197742, (-40787322777983), 83465974166, (-164005693684975), (-861135677614852)],
    ![63637449907784, (-38550895766295), 230233477782890, (-278841679988361), (-1972481201741620)],
    ![119935445547670, (-205215306100914), 419946548850, (-111233597378085), (-584850919766340)],
    ![100041370909427, (-60604007040433), 124018252277, (-149757361378433), (-1034581030866855)]]
  y0 := 144070972009554
  hy := 27307737406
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
  v0 := ![87504637204137, 55427377789810, 178041655836917, 77116184888311, 54396829149540]
  sl := ![(-376143472876914), (-312523445863409), (-480894665824926), (-358994097528163), (-323868963978758)]
  r := ![52988909043, 42374882798, 77422736062, 42678682800, 42939695092]
  C := ![![507929758435514, (-307618322599482), 512931436175, (-100605869110382), (-529957934557948)],
    ![67383252077545, (-40809428136753), 68046787353, (-163869220321488), (-861512173261845)],
    ![63707753067462, (-38583429715868), 230382313705768, (-278818223119176), (-1974674959115478)],
    ![120076555144539, (-205262063880771), 342259733845, (-111118631189364), (-584840045883495)],
    ![100145860156596, (-60651499552897), 101132014858, (-149597488475032), (-1034661566333159)]]
  y0 := 144132414418717
  hy := 34134671757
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
  v0 := ![87423360262771, 55359888983992, 177937781629678, 77038632224580, 54326886191376]
  sl := ![(-376373854741649), (-312333978761840), (-480843621272767), (-359041366679593), (-323710682717385)]
  r := ![23391607617, 18772663992, 33999194087, 18836187968, 18940813840]
  C := ![![508192979405331, (-307698337325068), 397624233480, (-100500640295412), (-529835456405050)],
    ![67436789316285, (-40831315638092), 52764407906, (-163734176329790), (-861885102826597)],
    ![63777407643851, (-38615650129365), 230529855292839, (-278795042367538), (-1976850307387493)],
    ![120216425075421, (-205308435136025), 265310530624, (-111004789830533), (-584828648994921)],
    ![100249396524533, (-60698541456703), 78437898722, (-149439235385744), (-1034740637753242)]]
  y0 := 144193216802784
  hy := 26667712310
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
  v0 := ![87359828043069, 55307191825294, 177856637573740, 76978037103711, 54272267036800]
  sl := ![(-376553648857218), (-312186028023701), (-480803782252527), (-359078270347193), (-323587118168047)]
  r := ![13286424002, 10674613553, 19299240217, 10699644573, 10757754182]
  C := ![![508398649839877, (-307760789881105), 307460584532, (-100418352794417), (-529739085062645)],
    ![67478652707140, (-40848423700187), 40808578094, (-163628678793022), (-862176701783440)],
    ![63831883086550, (-38640839751448), 230645299957154, (-278776954805579), (-1978552883469784)],
    ![120325857636359, (-205344732056406), 205144428479, (-110915801180430), (-584819304762914)],
    ![100330377852213, (-60735323247991), 60676078960, (-149315568831257), (-1034801979208516)]]
  y0 := 144240718665335
  hy := 20834150241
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
  v0 := ![87310172392805, 55266039539895, 177793248456353, 76930692833297, 54229610327628]
  sl := ![(-376693995486323), (-312070484388805), (-480772682057644), (-359107085656036), (-323490639776768)]
  r := ![6285895196, 5036800052, 9040428345, 5053062278, 5062471915]
  C := ![![508559347310451, (-307809544762833), 236971587196, (-100354018539808), (-529663376667043)],
    ![67511381225093, (-40861794461365), 31458037783, (-163546262354186), (-862404665461000)],
    ![63874477225223, (-38660529711310), 230735599925953, (-278762837783008), (-1979884909527637)],
    ![120411448887192, (-205373131260481), 158109446930, (-110846248359442), (-584811735770876)],
    ![100393701459255, (-60764077401501), 46780095391, (-149218935310671), (-1034849637673418)]]
  y0 := 144277829495451
  hy := 16276679875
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
  v0 := ![87271366045074, 55233899915115, 177743728560621, 76893702479146, 54196293622319]
  sl := ![(-376803569316335), (-311980242042601), (-480748399659428), (-359129587946888), (-323415300389645)]
  r := ![3852654231, 3098133311, 5560448313, 3100913490, 3111628373]
  C := ![![508684902718516, (-307847612338458), 181872423260, (-100303728700926), (-529603974174189)],
    ![67536964215112, (-40872243440091), 24146797508, (-163481876704786), (-862582855229521)],
    ![63907775340650, (-38675918910391), 230806213343705, (-278751817435818), (-1980926710117937)],
    ![120478376250512, (-205395343864673), 121344936318, (-110791891703780), (-584805658425200)],
    ![100443207713139, (-60786552745828), 35911916177, (-149143428806860), (-1034886709282849)]]
  y0 := 144306822331477
  hy := 12716156151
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
  v0 := ![87233059245673, 55202192291593, 177694862693845, 76857196568347, 54163422900919]
  sl := ![(-376911639316414), (-311891209518571), (-480724449315444), (-359151785769474), (-323340981800611)]
  r := ![6002488713, 4812907783, 8643701763, 4826009532, 4836163250]
  C := ![![508808815020510, (-307885159886952), 127472804548, (-100254075939434), (-529545133733379)],
    ![67562222451440, (-40882557549521), 16926487363, (-163418340157113), (-862758780767382)],
    ![63940653736263, (-38691111116210), 230875954987098, (-278740949541892), (-1981955798114805)],
    ![120544473867472, (-205417286283552), 85048326444, (-110738234391477), (-584799519950194)],
    ![100492092346721, (-60808741920671), 25176467994, (-149068905896553), (-1034923154096686)]]
  y0 := 144335433682816
  hy := 15895195188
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
  v0 := ![87201378011897, 55175982535884, 177654461113539, 76827010940919, 54136250339440]
  sl := ![(-377000947390716), (-311817612185222), (-480704656016580), (-359170133101434), (-323279555577524)]
  r := ![1459222286, 1190532972, 2134730520, 1180576807, 1192382955]
  C := ![![508911275194052, (-307916190659012), 82474890848, (-100213003452873), (-529496318385460)],
    ![67583115419873, (-40891087439595), 10952616574, (-163365808148563), (-862904300505220)],
    ![63967852143287, (-38703676488774), 230933662068930, (-278731969353480), (-1982807419562423)],
    ![120599163040959, (-205435445323611), 55025576580, (-110693857414942), (-584794338664972)],
    ![100532533589605, (-60827095584405), 16292446520, (-149007281230627), (-1034953183167876)]]
  y0 := 144359090203779
  hy := 7761325775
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
  v0 := ![87182860037015, 55160668428390, 177630851215945, 76809369758331, 54120373094994]
  sl := ![(-377053119394126), (-311774608963804), (-480693092750573), (-359180852604056), (-323243667362098)]
  r := ![904848907, 748414483, 1340262162, 735720647, 747686372]
  C := ![![508971155641208, (-307934318979814), 56170148285, (-100188992989268), (-529467721683213)],
    ![67595328976421, (-40896073115082), 7459832664, (-163335109085308), (-862989367584324)],
    ![63983752657048, (-38711021404345), 230967404146990, (-278726723712610), (-1983305420639748)],
    ![120631139352803, (-205446064384953), 37475315968, (-110667918558296), (-584791266363402)],
    ![100556176773441, (-60837824443968), 11097397756, (-148971264699568), (-1034970688405059)]]
  y0 := 144372915065315
  hy := 6063535761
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
  v0 := ![87168391086384, 55148705751462, 177612406378581, 76795587218128, 54107970224145]
  sl := ![(-377093868696947), (-311741016302979), (-480684060963665), (-359189225838691), (-323215634434729)]
  r := ![566316596, 478346030, 854877941, 464041516, 476071681]
  C := ![![509017938650161, (-307948478619387), 35615475760, (-100170230856982), (-529445345075942)],
    ![67604872721106, (-40899968588396), 4730245288, (-163311125764283), (-863055839300546)],
    ![63996177895550, (-38716760498955), 230993774435470, (-278722626782157), (-1983694645224434)],
    ![120656129046371, (-205454364078304), 23761620634, (-110647651279762), (-584788843358096)],
    ![100574652799420, (-60846207894730), 7037107805, (-148943125195921), (-1034984341914469)]]
  y0 := 144383715738389
  hy := 4737137313
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((144043664272148 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((144388452875702 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((144098279746960 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 144070972009554 27307737406 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((144166549090474 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 144132414418717 34134671757 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((144219884515094 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 144193216802784 26667712310 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((144261552815576 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 144240718665335 20834150241 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((144294106175326 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 144277829495451 16276679875 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((144319538487628 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 144306822331477 12716156151 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((144351328878004 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 144335433682816 15895195188 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((144366851529554 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 144359090203779 7761325775 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((144378978601076 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 144372915065315 6063535761 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 144383715738389 4737137313 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0280
#print axioms Run.R_T1b_0280.cover
