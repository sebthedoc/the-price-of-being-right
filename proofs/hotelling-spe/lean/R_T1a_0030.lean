import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0030

def b0 : BoxData 4 where
  v0 := ![86841694224736, 54879026544569, 76484605282766, 53828418112730]
  sl := ![(-377453736995419), (-311167128810438), (-359081244073158), (-322474147689658)]
  r := ![6346392606, 6745835512, 6500174705, 6569635548]
  C := ![![(-61503477002092), (-231272113865450), (-99909766611899), (-530528758521092)],
    ![(-8177873473841), (-30751335979836), (-162716023174991), (-864034945671026)],
    ![(-41028396653662), (-373323190697687), (-110277010499665), (-585579643090038)],
    ![(-12177385244265), (-45790738411413), (-148340388566323), (-1035605160849195)]]
  y0 := 144627442540978
  hy := 19721521757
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
  v0 := ![86794584001120, 54840196924128, 76439792001880, 53788179063401]
  sl := ![(-377498802418986), (-311086786222307), (-359062251782450), (-322366203694942)]
  r := ![3890083520, 4142812362, 3985312778, 4032933982]
  C := ![![(-61458084513901), (-231215791067452), (-99874065697507), (-530703937596186)],
    ![(-8173177421518), (-30748886790044), (-162629556004318), (-864169743549006)],
    ![(-40997419795804), (-373297088695178), (-110224559269293), (-585703678081849)],
    ![(-12172022473463), (-45793223582426), (-148253896526704), (-1035698300143499)]]
  y0 := 144662571501607
  hy := 15407438872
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
  v0 := ![86748088136705, 54801888046990, 76395570691032, 53748482678438]
  sl := ![(-377543248605186), (-311007544898440), (-359043543582512), (-322259742030945)]
  r := ![6058749163, 6440339982, 6205042395, 6271351708]
  C := ![![(-61413301880213), (-231160213407384), (-99838804551838), (-530876805565269)],
    ![(-8168540971533), (-30746460724252), (-162544214018259), (-864302747698939)],
    ![(-40966863956607), (-373271350001139), (-110172779750863), (-585826058684588)],
    ![(-12166727049251), (-45795668610359), (-148168541196614), (-1035790188702670)]]
  y0 := 144697238239069
  hy := 19259298590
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
  v0 := ![86689960610962, 54754015670358, 76340297289215, 53698880629661]
  sl := ![(-377598769620056), (-310908554785741), (-359020206040232), (-322126751471568)]
  r := ![11835113720, 12562302641, 12106922993, 12251840075]
  C := ![![(-61357341154495), (-231090746970590), (-99794686256155), (-531092882016787)],
    ![(-8162742353543), (-30743415413962), (-162437519032638), (-864468974923800)],
    ![(-40928687887237), (-373239204324492), (-110108029626504), (-585979003305129)],
    ![(-12160103272793), (-45798714476131), (-148061845171423), (-1035905014272969)]]
  y0 := 144740571660896
  hy := 24074123237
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
  v0 := ![86617289188975, 54694196621705, 76271210582694, 53636906848214]
  sl := ![(-377668113483003), (-310784913126369), (-358991108552044), (-321960648259423)]
  r := ![19568648547, 20757796036, 20012273720, 20253537618]
  C := ![![(-61287417669473), (-231003922703215), (-99739473005272), (-531362964351763)],
    ![(-8155489308238), (-30739588865164), (-162304122981935), (-864676715402693)],
    ![(-40880997012703), (-373199065397827), (-110027051823515), (-586170135596544)],
    ![(-12151816520824), (-45802505490102), (-147928472255810), (-1036048491528549)]]
  y0 := 144794738438179
  hy := 30092654046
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
  v0 := ![86545361630288, 54635024101130, 76202849033901, 53575610079932]
  sl := ![(-377736672180655), (-310662664164027), (-358962395456106), (-321796422687743)]
  r := ![9032305348, 9593225482, 9247433198, 9340642521]
  C := ![![(-61218252517110), (-230918012418616), (-99684763415880), (-531630218942461)],
    ![(-8148306596785), (-30735780368466), (-162172086629185), (-864882244454376)],
    ![(-40833834804779), (-373159391681757), (-109946873687669), (-586359224094855)],
    ![(-12143608390657), (-45806239117602), (-147796485519298), (-1036190414616269)]]
  y0 := 144848340978198
  hy := 23509885973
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
  v0 := ![86474367693248, 54576652979679, 76135392332218, 53515150494193]
  sl := ![(-377804267469844), (-310542125676952), (-358934139308563), (-321634501463967)]
  r := ![18581096395, 19713484075, 19000415143, 19229827821]
  C := ![![(-61150026620405), (-230833241818802), (-99630704023869), (-531893943082065)],
    ![(-8141213307343), (-30732000686413), (-162041758530723), (-865085023068888)],
    ![(-40787324180521), (-373120285791638), (-109867707826688), (-586545773272117)],
    ![(-12135500746788), (-45809906116065), (-147666232439283), (-1036330412393438)]]
  y0 := 144901238221637
  hy := 29387357466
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
  v0 := ![86385607417612, 54503720917574, 76051078910400, 53439618781785]
  sl := ![(-377888675854315), (-310391594621237), (-358898929482608), (-321432299983347)]
  r := ![31137506867, 33020922462, 31831792761, 32226223331]
  C := ![![(-61064784974489), (-230727291481760), (-99563032524479), (-532223578908512)],
    ![(-8132339592019), (-30727246288682), (-161878807861613), (-865338432197398)],
    ![(-40729229142904), (-373071467224638), (-109768690946525), (-586778888372030)],
    ![(-12125355682078), (-45814465341153), (-147503411933208), (-1036505329080983)]]
  y0 := 144967359775935
  hy := 36734196832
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
  v0 := ![86297752219416, 54431583357155, 75967651881722, 53364920592311]
  sl := ![(-377972111137998), (-310242786573274), (-358864206901529), (-321232423128027)]
  r := ![17655129800, 18734711722, 18051225595, 18269736660]
  C := ![![(-60980475751239), (-230622458848903), (-99495959622175), (-532549760016737)],
    ![(-8123550545242), (-30722508774278), (-161717510312663), (-865589131805491)],
    ![(-40671786442634), (-373023226744856), (-109670640463443), (-587009497485881)],
    ![(-12115304786337), (-45818950165737), (-147342282986560), (-1036678336040068)]]
  y0 := 145032792564042
  hy := 28698591275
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
  v0 := ![86211034006658, 54360428870547, 75885330476730, 53291250800395]
  sl := ![(-378054356987325), (-310096087243508), (-358830058442594), (-321035388707541)]
  r := ![29539752061, 31331648170, 30194401620, 30568567358]
  C := ![![(-60897319187890), (-230519019228052), (-99429665649777), (-532871628933876)],
    ![(-8114869574564), (-30717801710128), (-161558291983942), (-865836464948945)],
    ![(-40615145456293), (-372975688617650), (-109573816816819), (-587236996867160)],
    ![(-12105374902470), (-45823349650180), (-147183269841604), (-1036848981508509)]]
  y0 := 145097364394410
  hy := 35873239093
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((144607721019221 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((145133237633503 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((144647164062735 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 144627442540978 19721521757 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((144677978940479 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 144662571501607 15407438872 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((144716497537659 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 144697238239069 19259298590 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((144764645784133 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 144740571660896 24074123237 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((144824831092225 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 144794738438179 30092654046 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((144871850864171 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 144848340978198 23509885973 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((144930625579103 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 144901238221637 29387357466 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((145004093972767 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 144967359775935 36734196832 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((145061491155317 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 145032792564042 28698591275 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 145097364394410 35873239093 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0030
#print axioms Run.R_T1a_0030.cover
