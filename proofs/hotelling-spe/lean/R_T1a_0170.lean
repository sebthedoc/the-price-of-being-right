import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0170

def b0 : BoxData 4 where
  v0 := ![72891454111425, 43968706973587, 63511174634185, 42644113563264]
  sl := ![(-389396995757233), (-289405394066136), (-354867652294358), (-293409574095560)]
  r := ![59775484341, 63775733272, 60445488121, 61374859257]
  C := ![![(-48790042091594), (-215000949921937), (-88256268174272), (-581398341716704)],
    ![(-6722002885573), (-29621556855045), (-137020715601562), (-902639761226696)],
    ![(-32513176404715), (-366445860197777), (-94264873487332), (-620980721952233)],
    ![(-10472795854377), (-46150012594834), (-123113804967333), (-1061907993316718)]]
  y0 := 154862978241641
  hy := 39313650332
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
  v0 := ![72794567930373, 43896723861195, 63422890603161, 42571139867741]
  sl := ![(-389470116305948), (-289266213197409), (-354846889824865), (-293225332669508)]
  r := ![26040779837, 27821017900, 26334898987, 26695988205]
  C := ![![(-48706443866421), (-214890428974890), (-88168162064724), (-581745748036029)],
    ![(-6711513086670), (-29610864842044), (-136841698561546), (-902900485027331)],
    ![(-32458039346567), (-366403067978446), (-94150684283344), (-621219258447401)],
    ![(-10460166060481), (-46149736943433), (-122941223586534), (-1062083788402685)]]
  y0 := 154933005681294
  hy := 30713789321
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
  v0 := ![72698938748228, 43825721827724, 63335773256517, 42499171267599]
  sl := ![(-389542155171541), (-289128971700336), (-354826494148206), (-293043686273607)]
  r := ![56073714478, 59835533347, 56693768695, 57561040092]
  C := ![![(-48623989126406), (-214781371644646), (-88081107036381), (-582088581670400)],
    ![(-6701155603300), (-29600273814215), (-136664997053379), (-903157748300470)],
    ![(-32403664742913), (-366360886736743), (-94037940433028), (-621454625306398)],
    ![(-10447690166990), (-46149426752107), (-122770915118660), (-1062257234793078)]]
  y0 := 155002111707266
  hy := 38392236651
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
  v0 := ![72604288306512, 43755492555974, 63249568300557, 42427996222373]
  sl := ![(-389613326605507), (-288993265072496), (-354806402200034), (-292864098622349)]
  r := ![24727130098, 26421582128, 25003370112, 25345806122]
  C := ![![(-48542435817636), (-214673459506639), (-87994853074949), (-582427842721672)],
    ![(-6690900459778), (-29589754298924), (-136490097165221), (-903412302729811)],
    ![(-32349892616837), (-366319191601356), (-93926315203949), (-621687510432426)],
    ![(-10435332239794), (-46149082453004), (-122602382787091), (-1062428839986195)]]
  y0 := 155070497878800
  hy := 29993934883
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
  v0 := ![72510866327320, 43686219664187, 63164502395189, 42357800445985]
  sl := ![(-389683447352960), (-288859446347104), (-354786663379733), (-292687036016030)]
  r := ![52626694303, 56165969040, 53201003161, 54010835818]
  C := ![![(-48461997033716), (-214566976208841), (-87909630959385), (-582762638557926)],
    ![(-6680774869701), (-29579335360993), (-136317460587910), (-903663479720766)],
    ![(-32296863128400), (-366278090507564), (-93816104393413), (-621917302335059)],
    ![(-10423125241472), (-46148706256425), (-122436070053869), (-1062598153944401)]]
  y0 := 155137984232286
  hy := 37492418603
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
  v0 := ![72418400956701, 43617699937911, 63080327241578, 42288377648236]
  sl := ![(-389752725888269), (-288727121236676), (-354767216728794), (-292511975879834)]
  r := ![23481590276, 25094529993, 23741126835, 24065960421]
  C := ![![(-48382436675150), (-214461610851487), (-87825195835049), (-583093945818301)],
    ![(-6670749520249), (-29568987963644), (-136146585192730), (-903912013117711)],
    ![(-32244420295523), (-366237461834234), (-93706988551812), (-622144672561275)],
    ![(-10411033999717), (-46148298342231), (-122271491795503), (-1062765672004744)]]
  y0 := 155204767602922
  hy := 29290952033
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
  v0 := ![72327136134343, 43550112554396, 62997264169166, 42219909009239]
  sl := ![(-389820983759524), (-288596634100316), (-354748110132773), (-292339372930692)]
  r := ![39934791292, 42660070746, 40367391117, 40936716906]
  C := ![![(-48303962663487), (-214357640397169), (-87741773513062), (-583420892783695)],
    ![(-6660851007227), (-29558740654326), (-135977922008851), (-904157250086425)],
    ![(-32192700849596), (-366197410806811), (-93599256770554), (-622369024041187)],
    ![(-10399090753427), (-46147861029744), (-122109081067634), (-1062930954780902)]]
  y0 := 155270672244996
  hy := 36613690041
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
  v0 := ![72236806266561, 43483259271727, 62915070731511, 42152193351832]
  sl := ![(-389888423832908), (-288467600586118), (-354729284656629), (-292168717923626)]
  r := ![22300547318, 23836034551, 22544474212, 22852696113]
  C := ![![(-48226344700698), (-214254761291476), (-87659124210887), (-583744433183312)],
    ![(-6651050667416), (-29548564833778), (-135810980427439), (-904399907064543)],
    ![(-32141552697177), (-366157818960850), (-93492596730792), (-622591012364624)],
    ![(-10387261078201), (-46147394263325), (-121948364126822), (-1063094485751500)]]
  y0 := 155335890380381
  hy := 28604445344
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
  v0 := ![72147649642735, 43417314936727, 62833963053461, 42085407437160]
  sl := ![(-389954872323872), (-288340356602748), (-354710786725370), (-292000454296062)]
  r := ![37858182617, 40446856546, 38263754473, 38801905206]
  C := ![![(-48149785665762), (-214153243969961), (-87577468867497), (-584063715720613)],
    ![(-6641374492181), (-29538488536433), (-135646201058259), (-904639346603408)],
    ![(-32091109228293), (-366118788884394), (-93387290964357), (-622810054538669)],
    ![(-10375576503807), (-46146900461256), (-121789763866692), (-1063255835925482)]]
  y0 := 155400250382405
  hy := 35755556680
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
  v0 := ![72059406788270, 43352086153379, 62753704401956, 42019355067791]
  sl := ![(-390020526653941), (-288214527463346), (-354692559348787), (-291834085764170)]
  r := ![21180581560, 22642473871, 21409915927, 21702461938]
  C := ![![(-48074060913408), (-214052792048495), (-87496572685351), (-584379671754421)],
    ![(-6631794454817), (-29528483601631), (-135483104554631), (-904876268155370)],
    ![(-32041222135097), (-366080205179374), (-93283034133702), (-623026790584634)],
    ![(-10364003339989), (-46146379348324), (-121632817657137), (-1063415477217553)]]
  y0 := 155463939967741
  hy := 27934028656
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((154823664591309 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((155491873996397 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((154902291891973 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 154862978241641 39313650332 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((154963719470615 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 154933005681294 30713789321 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((155040503943917 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 155002111707266 38392236651 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((155100491813683 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 155070497878800 29993934883 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((155175476650889 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 155137984232286 37492418603 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((155234058554955 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 155204767602922 29290952033 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((155307285935037 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 155270672244996 36613690041 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((155364494825725 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 155335890380381 28604445344 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((155436005939085 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 155400250382405 35755556680 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 155463939967741 27934028656 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0170
#print axioms Run.R_T1a_0170.cover
