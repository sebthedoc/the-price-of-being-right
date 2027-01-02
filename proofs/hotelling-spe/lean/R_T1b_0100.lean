import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0100

def b0 : BoxData 5 where
  v0 := ![102795144776625, 69884696712106, 199201768086439, 92520135013851, 69221873051152]
  sl := ![(-325984286439885), (-353144918694691), (-492626966703724), (-349370965652485), (-358969788326182)]
  r := ![33733070891, 25476436770, 40966078110, 27119534901, 26598305075]
  C := ![![456890135010501, (-290583642440170), 21034815803865, (-118969986728858), (-535107527166515)],
    ![58123335922584, (-36966634577851), 2675946735006, (-190791398818899), (-791029596342492)],
    ![51701153285862, (-32882105103491), 204882427151759, (-283370406601025), (-1609052636773172)],
    ![96930453954569, (-198392736158226), 14361285538543, (-132034376653876), (-574454773311350)],
    ![82599398780201, (-52533491799658), 3802802918499, (-180152637674338), (-1006906438362779)]]
  y0 := 131889755509476
  hy := 35221016528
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
  v0 := ![102703318515771, 69785310819832, 199063084645381, 92421763615790, 69120842889394]
  sl := ![(-326323068218964), (-352863940560097), (-492540367349677), (-349431182957034), (-358719499229557)]
  r := ![73327103248, 55168322713, 89468471226, 58920015163, 57787936178]
  C := ![![457201426562564, (-290694861433162), 20920732432030, (-118872322343523), (-535193077342395)],
    ![58170761985691, (-36985758601035), 2661791665918, (-190621628498417), (-791470038896372)],
    ![51763996583340, (-32912250355723), 205025580476808, (-283346029512058), (-1611048372056794)],
    ![97046018975027, (-198418717100532), 14279801402411, (-131915240066177), (-574600813111450)],
    ![82688544301935, (-52574496778548), 3783682224137, (-179965731745991), (-1007156566537250)]]
  y0 := 131969002796664
  hy := 44026270660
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
  v0 := ![102612354892529, 69687038037494, 198925869804813, 92324400223746, 69020934451015]
  sl := ![(-326658245560342), (-352586142603510), (-492454816612368), (-349490817877182), (-358472132312881)]
  r := ![32017293562, 24196402267, 38953126763, 25737728096, 25251147598]
  C := ![![457509796619151, (-290804970124034), 20807586406267, (-118775368084677), (-535276312480289)],
    ![58217890434721, (-37004785501121), 2647754855880, (-190453533156116), (-791905955863780)],
    ![51826399133758, (-32942189572992), 205167473871378, (-283321791693744), (-1613027129618406)],
    ![97160845826788, (-198444697743008), 14199053040228, (-131797092561534), (-574744359424643)],
    ![82777113603099, (-52615258134771), 3764710518738, (-179780600970662), (-1007403249957402)]]
  y0 := 132047424591277
  hy := 34395523953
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
  v0 := ![102522496620607, 69590134160462, 198790483769882, 92228301634516, 68922408119613]
  sl := ![(-326988937509933), (-352312246645876), (-492370534407559), (-349549711863947), (-358228327286776)]
  r := ![68740965110, 51765681816, 84026555221, 55233213583, 54194036875]
  C := ![![457814421030000, (-290913675961499), 20695684393310, (-118679390528116), (-535357061526719)],
    ![58264589632339, (-37023661050689), 2633874126603, (-190287559140068), (-792336200013408)],
    ![51888188770949, (-32971839769442), 205307726491073, (-283297761820471), (-1614983582121446)],
    ![97274615415792, (-198470599557307), 14119256773383, (-131680254782646), (-574885067965420)],
    ![82864860478508, (-52655661470000), 3745939229919, (-179597739228341), (-1007645867915510)]]
  y0 := 132124814520171
  hy := 42994404941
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
  v0 := ![102433484876429, 69494313799453, 198656530799171, 92133188125990, 68824974052228]
  sl := ![(-327316109716860), (-352041444806597), (-492287269805579), (-349608035104795), (-357987362042066)]
  r := ![30391366865, 22982461152, 37040995088, 24428552611, 23974243938]
  C := ![![458116175964602, (-291021293322499), 20584708734417, (-118584120899407), (-535435607062724)],
    ![58310988365876, (-37042436262853), 2620109864054, (-190123226232034), (-792762026056443)],
    ![51949537955250, (-33001283334757), 205446740096854, (-283273874552469), (-1616923317795214)],
    ![97387643039830, (-198496488180253), 14040183614562, (-131564395430965), (-575023381920312)],
    ![82952028043438, (-52695817680079), 3727315091217, (-179416619691128), (-1007885155944403)]]
  y0 := 132201398303972
  hy := 33589378860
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
  v0 := ![102345557081558, 69399826433006, 198524362558671, 92039310548603, 68728886246166]
  sl := ![(-327638902365338), (-351774440941568), (-492205236944732), (-349665632564998), (-357749859965236)]
  r := ![51776533095, 39137365828, 63247936877, 41613550540, 40854696881]
  C := ![![458414255379773, (-291127536437117), 20474959973449, (-118489820761731), (-535511788374574)],
    ![58356957332576, (-37061057815761), 2606499146862, (-189960970630245), (-793182313149341)],
    ![52010277694845, (-33030438816015), 205584141710199, (-283250197342248), (-1618841116372960)],
    ![97499615166090, (-198522285851265), 13962045316590, (-131449828600567), (-575158969305174)],
    ![83038374449812, (-52735614347964), 3708888572219, (-179237725314733), (-1008120511583337)]]
  y0 := 132276974406407
  hy := 41986723575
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
  v0 := ![102258459890720, 69306393853708, 198393592735817, 91946395633095, 68633862093054]
  sl := ![(-327958258132345), (-351510447708091), (-492124191689996), (-349722670712960), (-357515117842430)]
  r := ![28850463328, 21831127482, 35224579481, 23188082657, 22763841670]
  C := ![![458709517035572, (-291232712716518), 20366126329097, (-118396225667841), (-535585872754199)],
    ![58402623593094, (-37079576217860), 2593003122618, (-189800322720834), (-793598286803024)],
    ![52070577780424, (-33059387382480), 205720325059444, (-283226665588100), (-1620742457663576)],
    ![97610842656849, (-198548058415748), 13884617570514, (-131336229103502), (-575292256930470)],
    ![83124139380073, (-52775160978418), 3690607368586, (-179060540484466), (-1008352647991591)]]
  y0 := 132351763257774
  hy := 32802127792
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
  v0 := ![102172425538766, 69214259386577, 198264564662291, 91854688419625, 68540149367189]
  sl := ![(-328273337834403), (-351250151469430), (-492044342567933), (-349778997957939), (-357283743182888)]
  r := ![49055145960, 37101868196, 60023044822, 39422365942, 38713958938]
  C := ![![459001172635872, (-291336543023282), 20258502315255, (-118303592224739), (-535657709302652)],
    ![58447860163154, (-37097939051563), 2579658138208, (-189641708771975), (-794008851951159)],
    ![52130272362555, (-33088049099642), 205854924891288, (-283203345526056), (-1622622226682730)],
    ![97721017501777, (-198573728916101), 13808107645027, (-131223904589465), (-575422924633216)],
    ![83209085310763, (-52814347125423), 3672521004114, (-178885537454372), (-1008580980363415)]]
  y0 := 132425568045306
  hy := 41002659740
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
  v0 := ![102087206057756, 69123151813904, 198136901225702, 91763921945152, 68447472503549]
  sl := ![(-328585061710762), (-350992784862138), (-491965452036921), (-349834777125542), (-357055051133516)]
  r := ![27390017187, 20739097771, 33499028555, 22012606740, 21616388490]
  C := ![![459290061846435, (-291439327932308), 20151781962855, (-118211660310211), (-535727550748278)],
    ![58492792347717, (-37116196292534), 2566426090412, (-189484669565775), (-794415205606728)],
    ![52189528555879, (-33116503906664), 205988327034866, (-283180173323471), (-1624485796505144)],
    ![97830446088006, (-198599363311836), 13732295829173, (-131112535926520), (-575551383496309)],
    ![83293448457504, (-52853280870109), 3654578123250, (-178712211621847), (-1008806200230447)]]
  y0 := 132498604032967
  hy := 32033327921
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
  v0 := ![102003028599658, 69033308465936, 198010937623225, 91674335572608, 68356073212211]
  sl := ![(-328892610715806), (-350739017215622), (-491887723172125), (-349889859999664), (-356829633759584)]
  r := ![46486930543, 35181736373, 56976207200, 37355678213, 36695189835]
  C := ![![459575413763071, (-291540794792370), 20046253848957, (-118120681633269), (-535795255506540)],
    ![58537295463212, (-37134296425045), 2553342605686, (-189329621656072), (-794816277884976)],
    ![52248183619992, (-33144673372112), 206120173823059, (-283157214006598), (-1626328155656443)],
    ![97938825885406, (-198624885480019), 13657384990969, (-131002424424362), (-575677324717554)],
    ![83376995586231, (-52891853725538), 3636827316325, (-178541024758443), (-1009027739870951)]]
  y0 := 132570679020789
  hy := 40041659901
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((131854534492948 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((132610720680690 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((131924976526004 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 131889755509476 35221016528 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((132013029067324 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 131969002796664 44026270660 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((132081820115230 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 132047424591277 34395523953 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((132167808925112 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 132124814520171 42994404941 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((132234987682832 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 132201398303972 33589378860 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((132318961129982 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 132276974406407 41986723575 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((132384565385566 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 132351763257774 32802127792 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((132466570705046 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 132425568045306 41002659740 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((132530637360888 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 132498604032967 32033327921 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 132570679020789 40041659901 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0100
#print axioms Run.R_T1b_0100.cover
