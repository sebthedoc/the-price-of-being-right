import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0140

def b0 : BoxData 4 where
  v0 := ![75805655953251, 46156736503954, 66177106479479, 44867375022834]
  sl := ![(-387134247666456), (-293658165698136), (-355540314450676), (-299052094380809)]
  r := ![33585945228, 35820872636, 34039164460, 34505566177]
  C := ![![(-51333046914676), (-218339753243622), (-90862053990487), (-570916278786786)],
    ![(-7035563462017), (-29925034311329), (-142401925781654), (-894758306562667)],
    ![(-34194715179072), (-367760616480711), (-97681939043249), (-613767867817387)],
    ![(-10847833165237), (-46140125297117), (-128321143036669), (-1056585554158097)]]
  y0 := 152750363642167
  hy := 35068947970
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
  v0 := ![75697119513546, 46074438629753, 66077442563808, 44783572509435]
  sl := ![(-387220720425935), (-293497381501802), (-355513533850355), (-298838339509143)]
  r := ![76363267293, 81349959447, 77383356357, 78589702337]
  C := ![![(-51237332610901), (-218214889172047), (-90766558018457), (-571307847811386)],
    ![(-7023958150060), (-29914364608013), (-142201626227333), (-895053275223859)],
    ![(-34131265137320), (-367710656247751), (-97555296693492), (-614037899126090)],
    ![(-10834036739176), (-46141124173632), (-128126628218787), (-1056785068789929)]]
  y0 := 152829268775099
  hy := 43836184962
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
  v0 := ![75589689819189, 45993042374086, 65978824186282, 44700701894411]
  sl := ![(-387306143915193), (-293338425710447), (-355487162080794), (-298627046709712)]
  r := ![31879655533, 34006168451, 32305015745, 32746807457]
  C := ![![(-51142671740818), (-218091338312339), (-90671916294714), (-571695331177007)],
    ![(-7012465275978), (-29903755217509), (-142003360044624), (-895345121912814)],
    ![(-34068526361984), (-367661283706050), (-97429897350652), (-614305064992547)],
    ![(-10820367720299), (-46142064871204), (-127934140940088), (-1056982445247538)]]
  y0 := 152907351979562
  hy := 34247019501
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
  v0 := ![75483650461931, 45912760330264, 65881510573583, 44618979113096]
  sl := ![(-387390298435512), (-293181710618424), (-355461263569325), (-298418763044009)]
  r := ![71512401503, 76196243511, 72456409387, 73579833581]
  C := ![![(-51049311380540), (-217969425325914), (-90578382931198), (-572077709615216)],
    ![(-7001115422350), (-29893235853359), (-141807650941149), (-895633080775435)],
    ![(-34006662054163), (-367612626169877), (-97306073830125), (-614568664696414)],
    ![(-10806862675297), (-46142946559090), (-127744187751182), (-1057177166778039)]]
  y0 := 152984407773439
  hy := 42808774376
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
  v0 := ![75378693021412, 45833356771833, 65785217607118, 44538163711707]
  sl := ![(-387473434434074), (-293026773288458), (-355435757932668), (-298212872272144)]
  r := ![30262369836, 32285854392, 30661711345, 31080275567]
  C := ![![(-50956977243813), (-217848794173091), (-90485690063156), (-572456098802586)],
    ![(-6989875814639), (-29882777590064), (-141613930006930), (-895917993787602)],
    ![(-33945489922911), (-367564539176789), (-97183467729705), (-614829469342870)],
    ![(-10793482796516), (-46143773420834), (-127556214624169), (-1057369803893559)]]
  y0 := 153060660902796
  hy := 33444354981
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
  v0 := ![75275094539005, 45755039126693, 65690198411135, 44458466322614]
  sl := ![(-387555338008932), (-292874015774136), (-355410707585141), (-298009907717832)]
  r := ![67005702623, 71406006790, 67878793001, 68925674802]
  C := ![![(-50865910382300), (-217729761857709), (-90394086430990), (-572829503365035)],
    ![(-6978776350041), (-29872409661647), (-141422708890153), (-896199113201178)],
    ![(-33885169147097), (-367517146802902), (-97062404371158), (-615086794795962)],
    ![(-10780263860885), (-46144544854358), (-127370716224686), (-1057559852137744)]]
  y0 := 153135910701503
  hy := 41805443726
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
  v0 := ![75172553670213, 45677577474552, 65596175575654, 44379652502404]
  sl := ![(-387636252823410), (-292722987005923), (-355386034876482), (-297809269120634)]
  r := ![28729342565, 30654917752, 29104377240, 29501018207]
  C := ![![(-50775843295311), (-217611980767121), (-90303309560947), (-573199012769167)],
    ![(-6967784965922), (-29862103504123), (-141233431674974), (-896477260907693)],
    ![(-33825522035571), (-367470308416589), (-96942533263363), (-615341393710481)],
    ![(-10767167866998), (-46145264651978), (-127187151512701), (-1057747868222700)]]
  y0 := 153210376648139
  hy := 32660502910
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
  v0 := ![75071341054862, 45601174207605, 65503396266916, 44301927716274]
  sl := ![(-387715970607238), (-292574079066293), (-355361800280492), (-297611476434109)]
  r := ![62814954756, 66950889375, 63623111800, 64599286573]
  C := ![![(-50687011162157), (-217495760429231), (-90213602920255), (-573563654974190)],
    ![(-6956930888411), (-29851887872969), (-141046598222461), (-896751706831420)],
    ![(-33766703848853), (-367424144944424), (-96824172395345), (-615592598136396)],
    ![(-10754229817207), (-46145932425199), (-127006003547841), (-1057933359689301)]]
  y0 := 153283862779686
  hy := 40825628637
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
  v0 := ![74971162266110, 45525605061976, 65411589623497, 44225063371995]
  sl := ![(-387794728439148), (-292426852419457), (-355337928770923), (-297415944921830)]
  r := ![27276084860, 29108615492, 27628405470, 28004353533]
  C := ![![(-50599153091454), (-217380761456500), (-90124709342285), (-573924493856688)],
    ![(-6946182753210), (-29841734571715), (-140861665323294), (-897023253272799)],
    ![(-33708541370678), (-367378519471495), (-96706979026241), (-615841142735358)],
    ![(-10741412502454), (-46146551597051), (-126826743974241), (-1058116869801078)]]
  y0 := 153356583430695
  hy := 31895022372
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
  v0 := ![74872281687810, 45451067520409, 65320996994596, 44149259899652]
  sl := ![(-387872323520623), (-292281689438537), (-355314478950539), (-297223181523862)]
  r := ![58914912835, 62804117211, 59663534371, 60574335362]
  C := ![![(-50512498538171), (-217267286078188), (-90036867118459), (-574280580161360)],
    ![(-6935569129461), (-29831671878733), (-140679121317859), (-897291187405693)],
    ![(-33651186044183), (-367333549860714), (-96591263970169), (-616086375354743)],
    ![(-10728750165514), (-46147121978350), (-126649844517934), (-1058297917804536)]]
  y0 := 153428347231032
  hy := 39868777965
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((152715294694197 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((153468216008997 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((152785432590137 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 152750363642167 35068947970 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((152873104960061 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 152829268775099 43836184962 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((152941598999063 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 152907351979562 34247019501 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((153027216547815 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 152984407773439 42808774376 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((153094105257777 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 153060660902796 33444354981 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((153177716145229 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 153135910701503 41805443726 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((153243037151049 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 153210376648139 32660502910 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((153324688408323 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 153283862779686 40825628637 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((153388478453067 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 153356583430695 31895022372 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 153428347231032 39868777965 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0140
#print axioms Run.R_T1a_0140.cover
