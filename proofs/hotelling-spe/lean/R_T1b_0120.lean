import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0120

def b0 : BoxData 5 where
  v0 := ![101033625801942, 68009256676629, 196570118145369, 90647602166215, 67313685298766]
  sl := ![(-332408304306431), (-347848455094366), (-491006494226047), (-350523173316297), (-354267456109261)]
  r := ![79165548513, 59843513643, 98347803170, 63553339291, 62512597091]
  C := ![![462860912217762, (-292704701109523), 18823015410305, (-117061015568519), (-536483669344763)],
    ![59058143778768, (-37347280503813), 2401698482435, (-187549253552208), (-799413578105429)],
    ![52932297264179, (-33473408189765), 207644113254508, (-282888043848837), (-1647660572183031)],
    ![99207292898106, (-198932881530917), 12792813646241, (-129727163851834), (-577060505970700)],
    ![84354214093063, (-53344048658450), 3430405614054, (-176571139059296), (-1011513222693609)]]
  y0 := 133395906649702
  hy := 44455172760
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
  v0 := ![100940063865000, 67911437240276, 196431997821552, 90548982865359, 67214055558111]
  sl := ![(-332745072298121), (-347572527022386), (-490922777152320), (-350584195538946), (-354023407781545)]
  r := ![33806039321, 25679069703, 41867954461, 27151563627, 26716369815]
  C := ![![463177916917484, (-292816566209377), 18704190838027, (-116957608182095), (-536541280111499)],
    ![59109199161695, (-37368259793347), 2386965572023, (-187377936228537), (-799855276546587)],
    ![52999144786005, (-33505542948923), 207791752150506, (-282861627817652), (-1649730970694520)],
    ![99331664370639, (-198963946447894), 12709184020645, (-129603409620745), (-577187524268029)],
    ![84449963246336, (-53388443945840), 3410283977561, (-176381176902056), (-1011746753442277)]]
  y0 := 133475092426180
  hy := 34730603718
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
  v0 := ![100847640141814, 67814980967450, 196295717939175, 90451644351246, 67115803999559]
  sl := ![(-333077301256218), (-347300475239851), (-490840305784205), (-350644457376723), (-353782880140921)]
  r := ![74142612482, 56101993112, 92285631753, 59520883018, 58570370023]
  C := ![![463491043455576, (-292926985712523), 18586681768720, (-116855267790465), (-536596673548390)],
    ![59159764690433, (-37389053771201), 2372394753554, (-187208793630737), (-800291268944066)],
    ![53065317400597, (-33537354586497), 207937693451489, (-282835462254458), (-1651778214521926)],
    ![99454852939730, (-198994859324970), 12626539391336, (-129481049506472), (-577311888116742)],
    ![84544789247030, (-53432424685477), 3390372079733, (-176193555645987), (-1011976353634101)]]
  y0 := 133553236284545
  hy := 43413254647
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
  v0 := ![100756088382331, 67719603766135, 196160880158909, 90355303304720, 67018641589243]
  sl := ![(-333405962221322), (-347031497205503), (-490758834356502), (-350704132896755), (-353545160435870)]
  r := ![32083177692, 24386975910, 39808402733, 25766131132, 25360955961]
  C := ![![463801193365995, (-293036279627600), 18470154370055, (-116753706923796), (-536650060785798)],
    ![59209980722957, (-37409719328138), 2357944524170, (-187041335921286), (-800722825547873)],
    ![53131000444461, (-33568931960145), 208082354958215, (-282809475163702), (-1653808145946752)],
    ![99577201355613, (-199025700612789), 12544642658575, (-129359735745258), (-577433994262275)],
    ![84638956036236, (-53476112487814), 3370613543195, (-176007734295045), (-1012202722122335)]]
  y0 := 133630566144384
  hy := 33916605192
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
  v0 := ![100665652746687, 67625553940660, 196027838484162, 90260213825521, 66922821617161]
  sl := ![(-333730192356796), (-346766291941040), (-490678572177695), (-350763063405429), (-353310863320910)]
  r := ![69478102910, 52623095133, 86642672615, 55776204377, 54907348120]
  C := ![![464107539070508, (-293144158393170), 18354923968810, (-116653203565155), (-536701349753876)],
    ![59259708198562, (-37430198443411), 2343653888012, (-186876007152989), (-801148809225998)],
    ![53196013612519, (-33600188162305), 208225348286382, (-282783739105080), (-1655815296784144)],
    ![99698371538913, (-199056379711807), 12463713195391, (-129239796434784), (-577553554572101)],
    ![84732203522610, (-53519385916851), 3351062032912, (-175824207898854), (-1012425291704446)]]
  y0 := 133706878506066
  hy := 42395756490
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
  v0 := ![100576072627864, 67532554551981, 195896204063672, 90166099128234, 66828062263631]
  sl := ![(-334050939420802), (-346504077319377), (-490599280171840), (-350821419167775), (-353079294748110)]
  r := ![30450684595, 23161634448, 37852010713, 24453575793, 24076287120]
  C := ![![464410962988690, (-293250934800936), 18240662962246, (-116553475039240), (-536750737524814)],
    ![59309085422681, (-37450547313659), 2329482126847, (-186712328387450), (-801570460910708)],
    ![53260539250714, (-33631210647485), 208367082937843, (-282758183059625), (-1657805397046796)],
    ![99818701162696, (-199086976896204), 12383518736952, (-129120890374096), (-577670950284213)],
    ![84824791690523, (-53562364887899), 3331662168594, (-175642447059162), (-1012644739482171)]]
  y0 := 133782395947313
  hy := 33121684757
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
  v0 := ![100487586845861, 67440847777576, 195766322513026, 90073207428455, 66734610613518]
  sl := ![(-334367361445236), (-346245534997213), (-490521162151968), (-350879045042953), (-352851053702858)]
  r := ![65142139583, 49387533803, 81387905901, 52296108808, 51502308882]
  C := ![![464710655884803, (-293356326099848), 18127680306711, (-116454793959558), (-536798140511339)],
    ![59357975921729, (-37470708968288), 2315467479681, (-186550733516269), (-801986669418478)],
    ![53324400479914, (-33661914178577), 208507178524101, (-282732878185986), (-1659773087957496)],
    ![99937858248069, (-199117402699529), 12304274012524, (-129003338842219), (-577785904199600)],
    ![84916465231789, (-53604930186835), 3312466617678, (-175462935805279), (-1012860515247663)]]
  y0 := 133856919738016
  hy := 41402105946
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
  v0 := ![100399940332416, 67350163639806, 195637814239028, 89981268326132, 66642191870602]
  sl := ![(-334680383452452), (-345989902704640), (-490443985530867), (-350936107569564), (-352625464307821)]
  r := ![28903683357, 21999505357, 35993530225, 23209943023, 22858564897]
  C := ![![465007481399331, (-293460638004665), 18015654557731, (-116356882431623), (-536843742445463)],
    ![59406515929391, (-37490738888354), 2301570001071, (-186390754281829), (-802398647061374)],
    ![53387776657042, (-33692384802669), 208646036384188, (-282707754464253), (-1661723988963726)],
    ![100056175365964, (-199147737135439), 12225751509914, (-128886807132993), (-577898782687282)],
    ![85007480153405, (-53647200010453), 3293420984665, (-175285156124266), (-1013073275092524)]]
  y0 := 133930667239232
  hy := 32345395270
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
  v0 := ![100313366674536, 67260738347457, 195511016670443, 89890524287372, 66551047072923]
  sl := ![(-334989183836704), (-345737845188865), (-490367948783997), (-350992455087468), (-352403110308138)]
  r := ![49213855975, 37445720125, 61432177547, 39517390807, 38935218176]
  C := ![![465300648266345, (-293563594420455), 17904888401586, (-116260007768246), (-536887467739624)],
    ![59454571533384, (-37510581145972), 2287827176334, (-186232814637762), (-802805308012464)],
    ![53450494288224, (-33722538933192), 208783283983417, (-282682881665640), (-1663652848891845)],
    ![100173326582156, (-199177891893325), 12148161400781, (-128771609821954), (-578009319035406)],
    ![85097585883208, (-53689057347021), 3274576951827, (-175109581253320), (-1013282485240698)]]
  y0 := 134003444378589
  hy := 40431744087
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
  v0 := ![100227616239581, 67172308698395, 195385559247928, 89800711152385, 66460908262568]
  sl := ![(-335294665419533), (-345488619497023), (-490292825619005), (-351048250483121), (-352183333480899)]
  r := ![27436970712, 20896271118, 34226512238, 22030833590, 21703290010]
  C := ![![465591001681094, (-293665494124134), 17795066479012, (-116163896837269), (-536929487471363)],
    ![59502276880687, (-37530290487973), 2274199821133, (-186076456791577), (-803207836642550)],
    ![53512729746411, (-33752461207734), 208919314633014, (-282658190788344), (-1665565178318476)],
    ![100289639348199, (-199207946648918), 12071280844002, (-128657418626499), (-578117865355727)],
    ![85187034436561, (-53730618655550), 3255881096231, (-174935704353916), (-1013488781488052)]]
  y0 := 134075463422743
  hy := 31587300067
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((133351451476942 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((134107050722810 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((133440361822462 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 133395906649702 44455172760 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((133509823029898 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 133475092426180 34730603718 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((133596649539192 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 133553236284545 43413254647 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((133664482749576 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 133630566144384 33916605192 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((133749274262556 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 133706878506066 42395756490 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((133815517632070 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 133782395947313 33121684757 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((133898321843962 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 133856919738016 41402105946 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((133963012634502 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 133930667239232 32345395270 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((134043876122676 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 134003444378589 40431744087 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 134075463422743 31587300067 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0120
#print axioms Run.R_T1b_0120.cover
