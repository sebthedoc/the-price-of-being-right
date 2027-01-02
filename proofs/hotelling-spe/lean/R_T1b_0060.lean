import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0060

def b0 : BoxData 5 where
  v0 := ![106326421749098, 73851896642073, 204668944021720, 96370858316181, 73247003833711]
  sl := ![(-312633039894151), (-364387955491954), (-496146349145739), (-347041032510745), (-369054973421082)]
  r := ![31862592126, 23815463153, 37309199077, 25684847840, 25024713547]
  C := ![![444935337573333, (-286266008270998), 25314078950442, (-122552863061229), (-530629972471402)],
    ![56426051203777, (-36303838055879), 3210294607806, (-197376834253134), (-773756352400995)],
    ![49408965903281, (-31789130346607), 199437491475353, (-284226386399831), (-1533566041638213)],
    ![92770699442026, (-197596430479679), 17473159568260, (-136501981755675), (-567947191860136)],
    ![79388675114155, (-51077712214995), 4516726409216, (-187348921102893), (-996420291896129)]]
  y0 := 128776943468553
  hy := 35373744653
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
  v0 := ![106237972086444, 73748902295599, 204528664938892, 96272719380054, 73142685795725]
  sl := ![(-312975129678073), (-364095420734818), (-496053510949098), (-347099784746387), (-368790937569810)]
  r := ![54256228610, 40537128941, 63668462038, 43730314346, 42622549668]
  C := ![![445234055369187, (-286374886961735), 25209564376714, (-122467553567162), (-530770959108473)],
    ![56465246558104, (-36318490028655), 3197114531082, (-197210657550449), (-774197846667403)],
    ![49463192508166, (-31814763476588), 199572552363477, (-284207179463107), (-1535429007296256)],
    ![92867711715800, (-197611183058610), 17395700767366, (-136393125686716), (-568132081350732)],
    ![79463526617384, (-51111001456896), 4499298437988, (-187168622113527), (-996704173351582)]]
  y0 := 128856534394022
  hy := 44217180816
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
  v0 := ![106150348552923, 73647062200140, 204389872918494, 96175586364649, 73039527856591]
  sl := ![(-313313635107707), (-363806196784773), (-495961786164516), (-347157964474618), (-368529970075355)]
  r := ![30248499361, 22621478031, 35477888315, 24379835907, 23760783857]
  C := ![![445530036317384, (-286482723354928), 25105885887260, (-122382800346272), (-530909140237843)],
    ![56504259448995, (-36333115185459), 3184049052217, (-197046088738209), (-774634727280675)],
    ![49517085337103, (-31840253863077), 199706413592301, (-284188023998788), (-1537275874501242)],
    ![92964202445264, (-197626079501808), 17318942455640, (-136285114819766), (-568314101136872)],
    ![79537981063819, (-51144155428128), 4482013138321, (-186990001554623), (-996984297883938)]]
  y0 := 128935296247350
  hy := 34544672512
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
  v0 := ![106063785104851, 73546641410162, 204252932251010, 96079715450007, 72937798804295]
  sl := ![(-313647664976823), (-363521035338706), (-495871411118324), (-347215417503909), (-368272746583863)]
  r := ![51413620367, 38435220263, 60431267980, 41432941410, 40396231912]
  C := ![![445822487102023, (-286589229398501), 25003325166281, (-122298838688244), (-531044196873972)],
    ![56542978560592, (-36347670030982), 3171133174575, (-196883565961368), (-775065846782658)],
    ![49570494051667, (-31865529671946), 199838716139145, (-284168976438922), (-1539101678255498)],
    ![93059899970044, (-197641069496666), 17243090178959, (-136178244451654), (-568492804603663)],
    ![79611828360099, (-51177078771949), 4464917067125, (-186813537197790), (-997259955450486)]]
  y0 := 129013021760502
  hy := 43180840640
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
  v0 := ![105978032560754, 73447344153030, 204117442596917, 95984827567638, 72837199310843]
  sl := ![(-313978193188151), (-363239095461512), (-495782117262163), (-347272310319414), (-368018505978315)]
  r := ![28718586292, 21489021998, 33738261685, 23143243962, 22562597768]
  C := ![![446112246649991, (-286694711601845), 24901591739260, (-122215435672018), (-531176566739814)],
    ![56581508391821, (-36362192143803), 3158329843095, (-196722620120146), (-775492464714304)],
    ![49623566111839, (-31890659989549), 199969839253721, (-284149987086034), (-1540911640763851)],
    ![93155066076108, (-197656185921012), 17167926185468, (-136072213654550), (-568668744698894)],
    ![79685270069392, (-51209859610475), 4447961421820, (-186638721873716), (-997531976643168)]]
  y0 := 129089937632892
  hy := 33735031750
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
  v0 := ![105893319797311, 73349428934597, 203983759603928, 95891172963913, 72737991563471]
  sl := ![(-314304349630171), (-362961110119668), (-495694134741889), (-347328492123042), (-367767906694845)]
  r := ![48725326267, 36445978266, 57363092662, 39260839925, 38290346971]
  C := ![![446398538786849, (-286798888396170), 24800961773858, (-122132822422286), (-531305944315322)],
    ![56619739359705, (-36376638583483), 3145673360227, (-196563679523715), (-775913460384314)],
    ![49676153763823, (-31915574181717), 200099431387964, (-284131111588596), (-1542700898024978)],
    ![93249433453135, (-197671378452590), 17093651681162, (-135967311922668), (-568841489394312)],
    ![79758099476729, (-51242404002221), 4431191870954, (-186466022920408), (-997799671584860)]]
  y0 := 129165841454329
  hy := 42168789687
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
  v0 := ![105809402878244, 73252607429880, 203851492480585, 95798479009690, 72639883716867]
  sl := ![(-314627085339544), (-362686259737563), (-495607202200418), (-347384125701370), (-367520207420232)]
  r := ![27268342103, 20414849856, 32085667091, 21971376107, 21426645835]
  C := ![![446682185226260, (-286902059776067), 24701150036873, (-122050769353638), (-531432748962800)],
    ![56657774988982, (-36391046888145), 3133127415971, (-196406285227646), (-776330063574618)],
    ![49728402487414, (-31940340525973), 200227864150615, (-284112300414245), (-1544474569473040)],
    ![93343260851514, (-197686681115000), 17020053374048, (-135863243493831), (-569011572872759)],
    ![79830515872368, (-51274799385982), 4414560542829, (-186294943742561), (-998063846506029)]]
  y0 := 129240954610958
  hy := 32944366942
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
  v0 := ![105726505700826, 73157131765574, 203720988439478, 95706990153564, 72543131526664]
  sl := ![(-314945550805237), (-362415259043878), (-495521543778307), (-347439063581374), (-367276049848993)]
  r := ![46182720290, 34563188537, 54454928750, 37206956201, 36298177141]
  C := ![![446962426608391, (-287003950522782), 24602427258009, (-121969503457482), (-531556688047544)],
    ![56695507433388, (-36405374683838), 3120725623561, (-196250855911993), (-776741179726902)],
    ![49780167098696, (-31964889584617), 200354793332354, (-284093608416461), (-1546227890363984)],
    ![93436285305115, (-197702043635084), 16947328210752, (-135760292139250), (-569178577164825)],
    ![79902315916039, (-51306953244002), 4398112230568, (-186125941450325), (-998323831066078)]]
  y0 := 129315079436577
  hy := 41180458677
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
  v0 := ![105644389478614, 73062720864881, 203591866005217, 95616440059383, 72447450431985]
  sl := ![(-315260674722056), (-362147309244977), (-495436905102210), (-347493464934797), (-367034711919763)]
  r := ![25893503147, 19395890773, 30515689813, 20860741540, 20349610065]
  C := ![![447240067707591, (-287104854223580), 24504513393418, (-121888798511264), (-531678163339386)],
    ![56733039188407, (-36419659422147), 3108432403580, (-196096942599003), (-777148009594688)],
    ![49831591070519, (-31989288802685), 200480583029364, (-284074986281116), (-1547965879017848)],
    ![93528762449588, (-197717501058007), 16875267281326, (-135658167241246), (-569343018383506)],
    ![79973696555757, (-51338952274672), 4381799976949, (-185958529845137), (-998580407916325)]]
  y0 := 129388432128595
  hy := 32172233341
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
  v0 := ![105563273228234, 72969620640055, 203464464157801, 95527067510816, 72353089921336]
  sl := ![(-315571627696175), (-361883107310194), (-495353504477030), (-347547185546362), (-366796819039774)]
  r := ![43777618545, 32780980678, 51698248718, 35264609478, 34413379655]
  C := ![![447514365655454, (-287204501878327), 24407673813951, (-121808877407346), (-531796894533719)],
    ![56770264145905, (-36433859305600), 3096280691628, (-195944954542800), (-777549484134715)],
    ![49882531772164, (-32013469934246), 200604896236817, (-284056488057250), (-1549683868225750)],
    ![93620433652641, (-197733003214133), 16804063352558, (-135557146928699), (-569504492111067)],
    ![80044457818583, (-51370705390062), 4365667712564, (-185793156012247), (-998832925645156)]]
  y0 := 129460819653612
  hy := 40215291676
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((128741569723900 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((129501034945288 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((128812317213206 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 128776943468553 35373744653 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((128900751574838 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 128856534394022 44217180816 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((128969840919862 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 128935296247350 34544672512 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((129056202601142 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 129013021760502 43180840640 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((129123672664642 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 129089937632892 33735031750 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((129208010244016 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 129165841454329 42168789687 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((129273898977900 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 129240954610958 32944366942 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((129356259895254 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 129315079436577 41180458677 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((129420604361936 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 129388432128595 32172233341 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 129460819653612 40215291676 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0060
#print axioms Run.R_T1b_0060.cover
