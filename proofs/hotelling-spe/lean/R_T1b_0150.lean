import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0150

def b0 : BoxData 5 where
  v0 := ![98399101313640, 65320223282603, 192741400909182, 87901275767732, 64570957641092]
  sl := ![(-341717395769225), (-340274409700463), (-488734853194878), (-352233856763046), (-347603662414625)]
  r := ![27484984675, 21069977700, 34991381408, 22060628175, 21803752722]
  C := ![![471774581880363, (-295818784790100), 15428131398755, (-114078802132932), (-537523447713439)],
    ![60543336303640, (-37962740809599), 1979908591278, (-182761755005289), (-811733481508136)],
    ![54865734031957, (-34402690164572), 211841770372819, (-282120309138851), (-1706788466126502)],
    ![102833141053299, (-199891268448848), 10425128198944, (-126202834369551), (-580213623178032)],
    ![87139734829630, (-54639591564027), 2849672980782, (-171235374477114), (-1017671697676289)]]
  y0 := 135595892650780
  hy := 31147482644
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
  v0 := ![98313983588302, 65235531179066, 192619724147997, 87813569492483, 64484436981017]
  sl := ![(-342012094916072), (-340036219753454), (-488664317577168), (-352288837538339), (-347395315600560)]
  r := ![46760469090, 35832135007, 59672448937, 37530252353, 37107228730]
  C := ![![472061986470758, (-295918056093626), 15316813531391, (-113980155703047), (-537537200733187)],
    ![60592839555351, (-37983391605973), 1966032536840, (-182608380031216), (-812127901395092)],
    ![54929871134610, (-34433487875504), 211978868000909, (-282094811665570), (-1708728920040699)],
    ![102954397285760, (-199924971584899), 10348180676970, (-126087729684611), (-580301159303247)],
    ![87232654116500, (-54682897953787), 2830404343590, (-171063493882387), (-1017856489914736)]]
  y0 := 135665974486729
  hy := 38934353305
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
  v0 := ![98229680289874, 65151779643453, 192499332128075, 87726763344963, 64398868615242]
  sl := ![(-342303595892127), (-339800695085496), (-488594626321061), (-352343272278244), (-347189375128218)]
  r := ![26091377353, 20015593328, 33276796470, 20941778975, 20703764872]
  C := ![![472346595638878, (-296016288396809), 15206463998996, (-113882320538115), (-537549617636239)],
    ![60641954895825, (-38003886500143), 1952273420548, (-182456555451845), (-812518353124618)],
    ![54993491401082, (-34464034166504), 212114750377664, (-282069523981275), (-1710652761716584)],
    ![103074736145177, (-199958511487626), 10271941191809, (-125973658240136), (-580386993018860)],
    ![87324853965644, (-54725871625560), 2811287855796, (-170893292671608), (-1018038655098442)]]
  y0 := 135735326303553
  hy := 30417463519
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
  v0 := ![98146415850041, 65069186969775, 192380541034257, 87641086231977, 64314475864944]
  sl := ![(-342591134668691), (-339568448682085), (-488525958800415), (-352397016500027), (-346986374324307)]
  r := ![44307898497, 33976476388, 56641686887, 35561318893, 35170113961]
  C := ![![472627652385195, (-296113222562463), 15097380104332, (-113785562210049), (-537560706577368)],
    ![60690548090304, (-38024169096766), 1938668354751, (-182306682940760), (-812903806143231)],
    ![55056421758700, (-34494245919491), 212249053082011, (-282044515262794), (-1712554814102644)],
    ![103193828397903, (-199991792822973), 10196613605657, (-125860926644747), (-580470925862758)],
    ![87416082453691, (-54768394842145), 2792375387633, (-170725223082244), (-1018217737777413)]]
  y0 := 135803765596470
  hy := 38021829398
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
  v0 := ![98063949938152, 64987510205645, 192263003771289, 87556288721736, 64231010768803]
  sl := ![(-342875552974851), (-339338796501896), (-488458110802871), (-352450225759784), (-346785712677778)]
  r := ![24770586953, 19015493293, 31647969408, 19881492935, 19660972427]
  C := ![![472905968650189, (-296209140734750), 14989250440868, (-113689606421643), (-537570539913973)],
    ![60738756015150, (-38044296162930), 1925178546544, (-182158327436754), (-813285381625224)],
    ![55118840239627, (-34524208591144), 212382161113896, (-282019715112002), (-1714440512469250)],
    ![103312009131311, (-200024905763620), 10121981379322, (-125749212352952), (-580553229487822)],
    ![87506596596035, (-54810587103221), 2773613315454, (-170558799137138), (-1018394283730230)]]
  y0 := 135871491980084
  hy := 29704554216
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
  v0 := ![97982502028931, 64906962286816, 192147029043431, 87472594414113, 64148691204466]
  sl := ![(-343156105398005), (-339112336417291), (-488391257047951), (-352502758874309), (-346587910042774)]
  r := ![41988697948, 32220200026, 53769030316, 33699581342, 33337758157]
  C := ![![473180804455823, (-296303789967276), 14882366139747, (-113594713382701), (-537579130837652)],
    ![60786447097591, (-38064212419553), 1911840365294, (-182011881342568), (-813662072360025)],
    ![55180577222694, (-34553840751147), 212513717614856, (-281995191243780), (-1716304784378832)],
    ![103428955403365, (-200057756466071), 10048244003741, (-125638815421086), (-580633713501218)],
    ![87596149381444, (-54852332985297), 2755052519567, (-170394462894066), (-1018567851262627)]]
  y0 := 135938327227070
  hy := 37130692770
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
  v0 := ![97901836970880, 64827306324077, 192032278000983, 87389759639881, 64067275346622]
  sl := ![(-343433613264852), (-338888401596467), (-488325198805441), (-352554767940206), (-346392381479290)]
  r := ![23518706457, 18066821925, 30100562262, 18876618398, 18672328721]
  C := ![![473452954046484, (-296397445836165), 14776421887283, (-113500613830360), (-537586542690747)],
    ![60833755849428, (-38083973709077), 1898615762636, (-181866919453613), (-814034973954584)],
    ![55241807541158, (-34583226313473), 212644099832680, (-281970874500912), (-1718152959085324)],
    ![103544996640357, (-200090434204665), 9975189438886, (-125529419773243), (-580712638300726)],
    ![87684993402093, (-54893749971174), 2736640345401, (-170231739031848), (-1018738969055302)]]
  y0 := 136004466273566
  hy := 29008353726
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
  v0 := ![97822169383619, 64748750031938, 191919052046332, 87308002813694, 63986975766972]
  sl := ![(-343707349319856), (-338667575189831), (-488260106272025), (-352606115003646), (-346199633732428)]
  r := ![39773725777, 30531311781, 51003410262, 31917971317, 31578600381]
  C := ![![473721694106389, (-296489861440012), 14671702749139, (-113407562695015), (-537592793346626)],
    ![60880553322525, (-38103525854007), 1885540376689, (-181723825109914), (-814403102018407)],
    ![55302364974389, (-34612285509726), 212772958334719, (-281946831159084), (-1719980066999304)],
    ![103659816112417, (-200122846628505), 9903012888145, (-125421319034580), (-580789821217435)],
    ![87772886492866, (-54934724920187), 2718426696684, (-170071059645473), (-1018907208709581)]]
  y0 := 136069735069449
  hy := 36260442157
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
  v0 := ![97743269194792, 64671062424523, 191807020376577, 87227085897591, 63907556616552]
  sl := ![(-343978114977619), (-338449207113235), (-488195786037269), (-352656948771245), (-346009096995730)]
  r := ![22312977801, 17142221581, 28591092201, 17905194810, 17711232475]
  C := ![![473987801522694, (-296581305927493), 14567909419191, (-113315295701200), (-537597937663027)],
    ![60926971673704, (-38122923769652), 1872576892647, (-181582182754958), (-814767527182544)],
    ![55362421182331, (-34641100722035), 212900662748240, (-281922993300909), (-1721791333022451)],
    ![103773737611009, (-200155082072159), 9831506730673, (-125314203505782), (-580865511876629)],
    ![87860076845042, (-54975373302608), 2700359876203, (-169911959860042), (-1019073082396404)]]
  y0 := 136134323982041
  hy := 28328470435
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
  v0 := ![97665346269068, 64594446128359, 191696477266579, 87147222239983, 63829225294982]
  sl := ![(-344245200691786), (-338233866175260), (-488132403902295), (-352707134449515), (-345821265257864)]
  r := ![37699024443, 28957302333, 48421548892, 30252632505, 29938234405]
  C := ![![474250569288796, (-296671538299519), 14465321003155, (-113224062582858), (-537601997858925)],
    ![60972884541653, (-38142114365109), 1859760229083, (-181442366869892), (-815127287365745)],
    ![55421813293608, (-34669593817927), 213026870931261, (-281899425785908), (-1723581888663052)],
    ![103886450537562, (-200187049677432), 9760861964908, (-125208360500803), (-580939535003130)],
    ![87946327072664, (-55015584229171), 2682488824552, (-169754862020733), (-1019236174569372)]]
  y0 := 136198063040519
  hy := 35410588043
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((135564745168136 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((136233473628562 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((135627040133424 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 135595892650780 31147482644 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((135704908840034 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 135665974486729 38934353305 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((135765743767072 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 135735326303553 30417463519 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((135841787425868 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 135803765596470 38021829398 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((135901196534300 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 135871491980084 29704554216 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((135975457919840 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 135938327227070 37130692770 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((136033474627292 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 136004466273566 29008353726 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((136105995511606 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 136069735069449 36260442157 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((136162652452476 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 136134323982041 28328470435 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 136198063040519 35410588043 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0150
#print axioms Run.R_T1b_0150.cover
