import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0210

def b0 : BoxData 5 where
  v0 := ![93339173744714, 60501926063302, 185708241940183, 82788519180682, 59633827487833]
  sl := ![(-358553674561077), (-326749785731427), (-484819668509424), (-355457699211961), (-335898426816329)]
  r := ![67510190715, 52539180745, 91626825353, 54191126805, 54019085663]
  C := ![![488752968337142, (-301545020075540), 8652748918105, (-108006394899421), (-536277593916064)],
    ![63615594134387, (-39248796126265), 1126233084975, (-173796489337152), (-834925704186616)],
    ![58831776413219, (-36297332904107), 220179844880114, (-280569025157387), (-1825900714130006)],
    ![110439866754873, (-202148554817155), 5800595508267, (-119262655999899), (-583949559107412)],
    ![92932589369819, (-57336448763752), 1645253152860, (-161087387438348), (-1027187212451629)]]
  y0 := 139663007312293
  hy := 39143911265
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
  v0 := ![93250320187830, 60421013891786, 185588153605628, 82700460699279, 59550645023338]
  sl := ![(-358836603044506), (-326523000502250), (-484755581857780), (-355513296078768), (-335704373538640)]
  r := ![28973850236, 22646578290, 39153906048, 23260412465, 23183438352]
  C := ![![489048700943996, (-301642075666010), 8531140364770, (-107896431558480), (-536219325526012)],
    ![63671520957859, (-39272182311225), 1110708772933, (-173641927085932), (-835329981193621)],
    ![58903901768154, (-36331545631091), 220330040270238, (-280541584771296), (-1828066863178432)],
    ![110580170172206, (-202192332738078), 5718470035920, (-119139397866622), (-583989505357902)],
    ![93038678104568, (-57385654897993), 1622999960394, (-160910590758776), (-1027328371924325)]]
  y0 := 139732732404233
  hy := 30581180675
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
  v0 := ![93162567076224, 60341221408295, 185469660932212, 82613547380576, 59468604164191]
  sl := ![(-359115584657526), (-326299359025564), (-484692433648284), (-355568161917696), (-335513083347186)]
  r := ![63223939081, 49256825798, 85980358915, 50755983102, 50612132286]
  C := ![![489340673652477, (-301737800344089), 8410957254488, (-107787732364523), (-536160584656476)],
    ![63726810020199, (-39295297762427), 1095358517909, (-173489379363498), (-835729207489348)],
    ![58975207873941, (-36365359466023), 220478516661868, (-280514492553485), (-1830208935076465)],
    ![110718947147805, (-202235693282998), 5637330720895, (-119017631742428), (-584028121864176)],
    ![93143583500167, (-57434301938829), 1600984225370, (-160736035493568), (-1027466929867432)]]
  y0 := 139801540060751
  hy := 38226475843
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
  v0 := ![93075660950070, 60262313896370, 185352417742673, 82527526205612, 59387463906001]
  sl := ![(-359391439232526), (-326078202947685), (-484630036052107), (-355622456164992), (-335323990403408)]
  r := ![27493126476, 21506370565, 37226103801, 22072857353, 22005478720]
  C := ![![489629732277105, (-301832474385640), 8291855550559, (-107679987298177), (-536101243079510)],
    ![63781618652810, (-39318208248440), 1080138590012, (-173338402368422), (-836124540441848)],
    ![59045897775716, (-36398870928613), 220625698917573, (-280487670694602), (-1832333037452757)],
    ![110856590763270, (-202278756852856), 5556944249238, (-118897007630930), (-584065549426932)],
    ![93247603437114, (-57482528164826), 1579143600084, (-160563215933961), (-1027603315893708)]]
  y0 := 139869630970845
  hy := 29864434251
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
  v0 := ![92989832931586, 60184497071045, 185236732013695, 82442624012184, 59307436103049]
  sl := ![(-359663446896206), (-325860108363161), (-484568549729924), (-355676035389018), (-335137584630481)]
  r := ![59242102495, 46203364762, 80721779505, 47564356648, 47445097210]
  C := ![![489915110561195, (-301925849738495), 8174155000074, (-107573486717617), (-536041499015106)],
    ![63835798814800, (-39340851885169), 1065090059108, (-173189394488343), (-836514932732112)],
    ![59115780656154, (-36431989793331), 220771191690521, (-280461190924240), (-1834433443316010)],
    ![110992727425450, (-202321404228986), 5477525423652, (-118777847962697), (-584101717029083)],
    ![93350456314940, (-57530203169441), 1557537383103, (-160392590173964), (-1027737195975352)]]
  y0 := 139936825947909
  hy := 37330542813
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
  v0 := ![92904835056499, 60107542073964, 185122265783701, 82358593625217, 59228285706746]
  sl := ![(-359932407009382), (-325644433412447), (-484507791890472), (-355729055344149), (-334953314840290)]
  r := ![26089656372, 20423962350, 35393098015, 20947020803, 20888048123]
  C := ![![490197635451771, (-302018199851052), 8057518483008, (-107467926643688), (-535981219402230)],
    ![63889504827180, (-39363293173572), 1050170030993, (-173041922152892), (-836901516083914)],
    ![59185055667485, (-36464810676421), 220915411445787, (-280434977098384), (-1836516143886693)],
    ![111127743088504, (-202363754053575), 5398845795987, (-118659810054132), (-584136757059182)],
    ![93452434452202, (-57577462606364), 1536104345315, (-160223663770959), (-1027868984979871)]]
  y0 := 140003320977294
  hy := 29164486572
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
  v0 := ![92820893309122, 60031649575176, 185009319749542, 82275656622230, 59150219416974]
  sl := ![(-360197617709751), (-325431740072749), (-484447919064333), (-355781376020100), (-334771658656543)]
  r := ![55540592015, 43361031291, 75821459121, 44597015105, 44499187246]
  C := ![![490476558239902, (-302109282808273), 7942258943695, (-107363591323096), (-535920603066325)],
    ![63942591767433, (-39385471568883), 1035418742886, (-172896374437268), (-837283266328062)],
    ![59253535966430, (-36497245289176), 221057970931777, (-280409099230716), (-1838575526154621)],
    ![111261271632848, (-202405689298052), 5321115528590, (-118543209249727), (-584170603544048)],
    ![93553262033785, (-57624178816670), 1514902638295, (-160056884385129), (-1027998359900460)]]
  y0 := 140068941072081
  hy := 36455608215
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
  v0 := ![92737765113225, 59956596420007, 184897563967689, 82193571539029, 59073007986354]
  sl := ![(-360459858399570), (-325221402537172), (-484388753346799), (-355833149565957), (-334592079127680)]
  r := ![24760734513, 19398658536, 33653906883, 19881185948, 19830087831]
  C := ![![490752687386951, (-302199365390969), 7828046073644, (-107260182739833), (-535859512575542)],
    ![63995210978598, (-39407450316303), 1020794124838, (-172752327776959), (-837661290110105)],
    ![59321416858610, (-36529386368149), 221199278352952, (-280383482821477), (-1840617466647672)],
    ![111393691950402, (-202447326831278), 5244110952619, (-118427710056748), (-584203380888497)],
    ![93653225872809, (-57670484855164), 1493872139511, (-159891768609120), (-1028125721408761)]]
  y0 := 140133877624213
  hy := 28480943917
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
  v0 := ![92655671422296, 59882578362292, 184787292028743, 82112554813498, 58996853090168]
  sl := ![(-360718444764057), (-325013969027556), (-484330447254104), (-355884239314295), (-334415041907568)]
  r := ![42112898761, 32984538800, 57391279460, 33816304516, 33744267373]
  C := ![![491025291346028, (-302288211666979), 7715186139372, (-107157979136900), (-535798147104884)],
    ![64047220602031, (-39429170185828), 1006335594852, (-172610162149478), (-838034585916287)],
    ![59388515406637, (-36561147525857), 221338954411162, (-280358196205679), (-1842636464491689)],
    ![111524645281438, (-202488551793894), 5168037680221, (-118313620874903), (-584235027889141)],
    ![93752055844942, (-57716255763084), 1473069869394, (-159728753897667), (-1028250757117546)]]
  y0 := 140197959748026
  hy := 35601179896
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
  v0 := ![92574374942140, 59809377801069, 184678181814474, 82032370562261, 58921531132029]
  sl := ![(-360974136747892), (-324808829361378), (-484272827622318), (-355934793884493), (-334240023880577)]
  r := ![23501595590, 18426278241, 32001886407, 18871302422, 18827334487]
  C := ![![491295160469576, (-302376081906482), 7603355538420, (-107056688382690), (-535736365288200)],
    ![64098769036698, (-39450693179677), 992001895755, (-172469463775092), (-838404235866412)],
    ![59455023117142, (-36592619643633), 221477399186011, (-280333166505734), (-1844638283231281)],
    ![111654503524385, (-202529479270239), 5092676736181, (-118200613280385), (-584265661375202)],
    ![93850033317005, (-57761622023847), 1452436799743, (-159567367651251), (-1028373854030532)]]
  y0 := 140261374349715
  hy := 27813421793
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((139623863401028 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((140289187771508 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((139702151223558 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 139663007312293 39143911265 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((139763313584908 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 139732732404233 30581180675 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((139839766536594 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 139801540060751 38226475843 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((139899495405096 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 139869630970845 29864434251 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((139974156490722 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 139936825947909 37330542813 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((140032485463866 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 140003320977294 29164486572 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((140105396680296 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 140068941072081 36455608215 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((140162358568130 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 140133877624213 28480943917 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((140233560927922 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 140197959748026 35601179896 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 140261374349715 27813421793 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0210
#print axioms Run.R_T1b_0210.cover
