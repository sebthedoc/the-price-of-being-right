import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0180

def b0 : BoxData 5 where
  v0 := ![95866844212324, 62855510502920, 189172291458825, 85317673674542, 62049346640564]
  sl := ![(-350318765306119), (-333350252895769), (-486707451422147), (-353859857894465), (-341578735576559)]
  r := ![37762793108, 29206689730, 49522074468, 30304770550, 30083011911]
  C := ![![480301901088414, (-298731228435254), 12075921529218, (-111089641757270), (-537417101189392)],
    ![62050585288961, (-38593325419892), 1560097924021, (-178235589811389), (-823393698228668)],
    ![56813703558622, (-35336165477511), 215964397376312, (-281349924834390), (-1765401737665936)],
    ![106542241026745, (-200959719402701), 8123602660332, (-122751690576876), (-582449466909390)],
    ![89974028197853, (-55960744502373), 2262159074788, (-166138067876293), (-1022802045687648)]]
  y0 := 137655740043723
  hy := 34917535663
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
  v0 := ![95789406644149, 62781873719431, 189064751468479, 85239476643742, 61973888550952]
  sl := ![(-350576322778609), (-333143602454030), (-486647683077455), (-353909227172665), (-341399949112514)]
  r := ![21202824818, 16414985462, 27786889926, 17015559651, 16888539221]
  C := ![![480561810551026, (-298818884582834), 11972141028965, (-110996562561428), (-537397284053047)],
    ![62097713808608, (-38613075712686), 1547028022140, (-178098401977592), (-823748229988719)],
    ![56874502228746, (-35365222421046), 216091977484672, (-281326082482369), (-1767224311793752)],
    ![106658862077542, (-200994426867113), 8052816433769, (-122645372730836), (-582506061077489)],
    ![90062859438960, (-56002126280139), 2243718146140, (-165982751235411), (-1022947140722801)]]
  y0 := 137717936904122
  hy := 27279324736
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
  v0 := ![95712932212864, 62709250591827, 188958639416425, 85162297825243, 61899462041255]
  sl := ![(-350830353714616), (-332939807379312), (-486588782718581), (-353957959140010), (-341223692235735)]
  r := ![35793518015, 27702382397, 47017070853, 28724910911, 28521458885]
  C := ![![480818430659633, (-298905364052072), 11869580687907, (-110904550177812), (-537376763792191)],
    ![62144311181521, (-38632603854212), 1534106990973, (-177962993229033), (-824098255692353)],
    ![56934611975812, (-35393944646520), 216218063402513, (-281302526354578), (-1769026056273582)],
    ![106774211456513, (-201028814445921), 7982886962325, (-122540337275526), (-582561279472638)],
    ![90150704073284, (-56043045154504), 2225478450569, (-165829401055097), (-1023089755168001)]]
  y0 := 137779315384778
  hy := 34099155920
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
  v0 := ![95637199873413, 62637427688359, 188853645333459, 85085912490460, 61825848625119]
  sl := ![(-351081602761441), (-332738268183838), (-486530575511023), (-354006195190271), (-341049444317030)]
  r := ![20134026980, 15598121785, 26430334020, 16158233025, 16041537712]
  C := ![![481072504509952, (-298990919323201), 11767946684630, (-110813342189678), (-537355513954636)],
    ![62190509837846, (-38651965213721), 1521297927445, (-177828969867134), (-824444792154560)],
    ![56994203957898, (-35422414038866), 216343016902827, (-281279189214855), (-1770812124841563)],
    ![106888616041036, (-201062977278735), 7913612902442, (-122436282380060), (-582615305211844)],
    ![90237811478462, (-56083617248387), 2207388168023, (-165677573086777), (-1023230324611834)]]
  y0 := 137840054506260
  hy := 26639965562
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
  v0 := ![95562410875035, 62566592444541, 188750045056939, 85010522020418, 61753240650419]
  sl := ![(-351329412417141), (-332539510287864), (-486473211672506), (-354053807675433), (-340877657532873)]
  r := ![33930744225, 26278229808, 44642313172, 27230524131, 27043904897]
  C := ![![481323358276990, (-299075325519560), 11667511649809, (-110723184404550), (-537333623056243)],
    ![62236184826570, (-38671107304521), 1508635305178, (-177696685782015), (-824786923381732)],
    ![57053117307393, (-35450553847409), 216466503310376, (-281256133886752), (-1772577718083752)],
    ![107001765460772, (-201096820450474), 7845179107535, (-122333486263007), (-582668017644034)],
    ![90323945778414, (-56123732666106), 2189496253410, (-165527669810642), (-1023368498297358)]]
  y0 := 137899994428774
  hy := 33299956952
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
  v0 := ![95468850441304, 62478107887394, 188620561876046, 84916269672946, 61662532096147]
  sl := ![(-351638986343547), (-332291243400578), (-486401614891067), (-354113338364152), (-340663158895782)]
  r := ![76397647376, 58917012291, 101102383082, 61291110961, 60876578690]
  C := ![![481637096202770, (-299180799814290), 11541774871451, (-110610278290728), (-537304972261041)],
    ![62293395724835, (-38695084126697), 1492776106954, (-177531297351011), (-825214805415690)],
    ![57126906002188, (-35485791197144), 216621109437215, (-281227280165105), (-1774788951179276)],
    ![107143551331482, (-201139305355862), 7759537315424, (-122204837514401), (-582733066192778)],
    ![90431854833816, (-56173984253240), 2167075829351, (-165340189094630), (-1023540451565708)]]
  y0 := 137974919331916
  hy := 41624946190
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
  v0 := ![95376183501467, 62390610074693, 188492446224066, 84822983519098, 61572824596402]
  sl := ![(-351945127781778), (-332045759599190), (-486330881794276), (-354172264905472), (-340451151022601)]
  r := ![32192674361, 24952446102, 42442361526, 25836366280, 25666817622]
  C := ![![481947751472160, (-299285137852212), 11417137047194, (-110498320415546), (-537275210756982)],
    ![62350138277123, (-38718864591385), 1477048230741, (-177367595808937), (-825638471420878)],
    ![57200086476740, (-35520729610331), 216774377433944, (-281198690042392), (-1776981807656058)],
    ![107284241689776, (-201181545097049), 7674678696787, (-122077361512054), (-582796515688616)],
    ![90538902995633, (-56223829204028), 2144828065794, (-165154550636501), (-1023709777122544)]]
  y0 := 138049063767316
  hy := 32519489210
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
  v0 := ![95284656832856, 62304326917171, 188366034555333, 84730909595613, 61484352174352]
  sl := ![(-352247036384815), (-331803697479032), (-486261194082054), (-354230431106840), (-340242182283051)]
  r := ![71499474976, 55200561668, 94814267593, 57366626633, 57000332028]
  C := ![![482254498688351, (-299388065371564), 11293933913353, (-110387614086172), (-537244465352456)],
    ![62406258082780, (-38742383793824), 1461494203752, (-177206013780662), (-826056800709788)],
    ![57272460085117, (-35555274384354), 216925895345091, (-281170440937347), (-1779150370757257)],
    ![107423452392926, (-201223420999448), 7590830368492, (-121951400319480), (-582858231196466)],
    ![90644798594557, (-56273131636989), 2122813509673, (-164971247371633), (-1023876057835533)]]
  y0 := 138122232618038
  hy := 40649361512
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
  v0 := ![95194006334560, 62219004462192, 188240957493482, 84639779888909, 61396854783768]
  sl := ![(-352545597981420), (-331564343790785), (-486192344165151), (-354288005541316), (-340035633864562)]
  r := ![30541322986, 23689100646, 40342520240, 24510920425, 24355877822]
  C := ![![482558224878506, (-299489882929728), 11171813691433, (-110277844874498), (-537212693883228)],
    ![62461913883457, (-38765708078508), 1446069777159, (-177046081750352), (-826471007642392)],
    ![57344232000710, (-35589523591504), 217076096624397, (-281142452552285), (-1781300821764388)],
    ![107561575888017, (-201265047871703), 7507751498729, (-121826592974968), (-582918424091549)],
    ![90749840775000, (-56322030769321), 2100969916989, (-164789748959290), (-1024039806585623)]]
  y0 := 138194639293231
  hy := 31757313681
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
  v0 := ![95104473338455, 62134865009390, 188117543531504, 84549834736165, 61310560732891]
  sl := ![(-352840032097646), (-331328321379314), (-486124509013663), (-354344835665779), (-339832040248876)]
  r := ![66952687383, 51745923252, 88962347973, 53723270526, 53399785827]
  C := ![![482858123362255, (-299590322974162), 11051105113092, (-110169309871425), (-537180026335966)],
    ![62516954426301, (-38788773889768), 1430816633890, (-176888222286652), (-826879996467279)],
    ![57415207600708, (-35623384502573), 217224577705654, (-281114800545948), (-1783427360780257)],
    ![107698235470261, (-201306309049469), 7425664351069, (-121703274150528), (-582976966577424)],
    ![90853743667024, (-56370393479318), 2079356694242, (-164610537189297), (-1024200619694570)]]
  y0 := 138266093249013
  hy := 39696642101
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((137620822508060 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((138305789891114 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((137690657579386 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 137655740043723 34917535663 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((137745216228858 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 137717936904122 27279324736 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((137813414540698 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 137779315384778 34099155920 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((137866694471822 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 137840054506260 26639965562 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((137933294385726 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 137899994428774 33299956952 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((138016544278106 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 137974919331916 41624946190 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((138081583256526 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 138049063767316 32519489210 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((138162881979550 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 138122232618038 40649361512 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((138226396606912 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 138194639293231 31757313681 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 138266093249013 39696642101 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0180
#print axioms Run.R_T1b_0180.cover
