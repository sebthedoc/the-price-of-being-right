import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0130

def b0 : BoxData 5 where
  v0 := ![100142917487055, 67085105086471, 195261771409497, 89712065769436, 66372010584721]
  sl := ![(-335596026463173), (-345242873909204), (-490218809326508), (-351103345505971), (-351966702746772)]
  r := ![46631845496, 35504751077, 58309781343, 37442335335, 36901237185]
  C := ![![465877767980285, (-293766067525542), 17686485306600, (-116068811720949), (-536969733593746)],
    ![59549500593227, (-37549812020913), 2260724678543, (-185922094977876), (-803605171903555)],
    ![53574312881250, (-33782069669772), 209053763511711, (-282633750230677), (-1667455831883412)],
    ![100404793715810, (-199237814267146), 11995315538779, (-128544541533507), (-578224164996190)],
    ![85275579928005, (-53771769105904), 3237384127487, (-174763988095597), (-1013691645947772)]]
  y0 := 134146534847893
  hy := 39484125083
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
  v0 := ![100059026117971, 66998870904634, 195139291411062, 89624330077087, 66284092739989]
  sl := ![(-335894148111906), (-344999884265721), (-490145679721550), (-351157899463284), (-351752577037332)]
  r := ![26047475045, 19850820521, 32549353187, 20914141937, 20609002613]
  C := ![![466161774246037, (-293865606601817), 17578835535686, (-115974484026569), (-537008365184552)],
    ![59596374720251, (-37569199741359), 2247363313787, (-185769281656417), (-803998470886014)],
    ![53635417090002, (-33811447547340), 209187016036839, (-282609492024856), (-1669330212977096)],
    ![100519112007103, (-199267574014665), 11920047234195, (-128432656609809), (-578328556397334)],
    ![85363470372931, (-53812623403861), 3219033583069, (-174593936605092), (-1013891694808433)]]
  y0 := 134216865945696
  hy := 30846972720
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
  v0 := ![99976165568155, 66913830881281, 195018440891156, 89537735434461, 66197384130467]
  sl := ![(-336188248013171), (-344760282809229), (-490073625057664), (-351211767443963), (-351541510851904)]
  r := ![44189270048, 33666244770, 55347978046, 35479265921, 34975842316]
  C := ![![466442264056106, (-293963848119144), 17472407613440, (-115881170677079), (-537045321301101)],
    ![59642770389684, (-37588399781305), 2234151739127, (-185618421557448), (-804386696756711)],
    ![53695875523176, (-33840514492959), 209318714961760, (-282585483211645), (-1671183280277172)],
    ![100632280198381, (-199297139948790), 11845677241124, (-128322065367999), (-578430792557714)],
    ![85450464521306, (-53853068878917), 3200879212555, (-174426002204996), (-1014088425549486)]]
  y0 := 134286271634316
  hy := 38558715900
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
  v0 := ![99894096771514, 66829734829319, 194898866707836, 89452029739705, 66111629940688]
  sl := ![(-336479186146238), (-344523363665086), (-490002431076033), (-351265105247757), (-351332879792304)]
  r := ![24730442740, 18859130378, 30956013580, 19855828221, 19571530231]
  C := ![![466720046709502, (-294061077391760), 17366898125826, (-115788607992271), (-537080749646357)],
    ![59688817545636, (-37607465373423), 2221052257932, (-185469077182974), (-804770979969543)],
    ![53755858613606, (-33869352326910), 209449237942674, (-282561656870277), (-1673020331662214)],
    ![100744615478923, (-199326590861811), 11771991818739, (-128212452147685), (-578531198808105)],
    ![85536806385703, (-53893218471685), 3182869501712, (-174259699780035), (-1014282435415651)]]
  y0 := 134354954347012
  hy := 30123996796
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
  v0 := ![99813038242367, 66746801957041, 194780882886738, 89367438988617, 66027053975349]
  sl := ![(-336766199072329), (-344289743455929), (-489932281136095), (-351317771233892), (-351127224327449)]
  r := ![41880150635, 31927527666, 52542749693, 33623925406, 33155771730]
  C := ![![466994382669053, (-294157037396679), 17262591550657, (-115697047807973), (-537114595967182)],
    ![59734389792805, (-37626343665470), 2208100163063, (-185321643969355), (-805150307355507)],
    ![53815202769195, (-33897882289317), 209578235170417, (-282538078700056), (-1674836428087118)],
    ![100855809685875, (-199355842017620), 11699187972670, (-128104112100974), (-578629537405873)],
    ![85622259298479, (-53932961648277), 3165053252817, (-174095471522833), (-1014473236748482)]]
  y0 := 134422733339803
  hy := 37654995995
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
  v0 := ![99732756047980, 66664788327300, 194664144680284, 89283716903231, 65943407733339]
  sl := ![(-337050126106831), (-344058734099237), (-489862966729887), (-351369917765032), (-350923936260311)]
  r := ![23481992473, 17918374477, 29442253693, 18852753101, 18587849470]
  C := ![![467266063778331, (-294252006920802), 17159190331349, (-115606231125847), (-537146997188117)],
    ![59779614966108, (-37645087114811), 2195258484735, (-185175694253795), (-805525783358701)],
    ![53874075472369, (-33926184796223), 209706076671620, (-282514682837558), (-1676636763582066)],
    ![100966174878476, (-199384971674338), 11627056392826, (-127996735761365), (-578726121109898)],
    ![85707063271616, (-53972409575469), 3147379887867, (-173932842870884), (-1014661408488218)]]
  y0 := 134489806301418
  hy := 29417965620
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
  v0 := ![99653463881672, 66583907769631, 194548958683242, 89201084239019, 65860909563696]
  sl := ![(-337330222264483), (-343830937003160), (-489794666461141), (-351421406402614), (-350723542408545)]
  r := ![39696094017, 30281646833, 49883545970, 31869246442, 31433789276]
  C := ![![467534367034916, (-294345735009348), 17056973076103, (-115516404767561), (-537177905351534)],
    ![59824369116907, (-37663643874701), 2182561807795, (-185031614385054), (-805896417936675)],
    ![53932316344263, (-33954182653536), 209832419939091, (-282491533657347), (-1678416499634216)],
    ![101075408688844, (-199413896314160), 11555789861618, (-127890612033605), (-578820721061204)],
    ![85790986165271, (-54011453832029), 3129897274662, (-173772246100081), (-1014846477352460)]]
  y0 := 134555996724063
  hy := 36772457025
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
  v0 := ![99574932845792, 66503922431757, 194434988339795, 89119300409204, 65779317114947]
  sl := ![(-337607306686973), (-343605681399063), (-489727177403240), (-351472386141448), (-350525450321826)]
  r := ![22298455126, 17025877583, 28004048727, 17901950110, 17655100878]
  C := ![![467800067152015, (-294438494056034), 16955648007566, (-115427314382609), (-537207447172545)],
    ![59868777969954, (-37682065617832), 2169973878118, (-184888986331488), (-806263290134343)],
    ![53990089933435, (-33981954878140), 209957627500233, (-282468566361205), (-1680180728077551)],
    ![101183818054707, (-199442693606384), 11485183421116, (-127785437564242), (-578913637962049)],
    ![85874263997756, (-54050203805236), 3112555759385, (-173613216997602), (-1015029004593174)]]
  y0 := 134621497663138
  hy := 28728482050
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
  v0 := ![99497371911510, 66425040901915, 194322532991427, 89038581049168, 65698843418374]
  sl := ![(-337880652393212), (-343383553874656), (-489660673538167), (-351522721678100), (-350330173534328)]
  r := ![37630099831, 28723500811, 47362609238, 30209578271, 29804443001]
  C := ![![468062457317319, (-294530039034531), 16855487963681, (-115339201852093), (-537235580614727)],
    ![59912719992384, (-37700301492155), 2157528583880, (-184748187556435), (-806625432510764)],
    ![54047239029508, (-34009425819593), 210081364015988, (-282445844016239), (-1681924709202506)],
    ![101291106335376, (-199471281260922), 11415425711464, (-127681495123030), (-579004651477880)],
    ![85956669101057, (-54088553161719), 3095402288265, (-173456178132134), (-1015208530835376)]]
  y0 := 134686136747750
  hy := 35910602562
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
  v0 := ![99400332487758, 66326510692147, 194181985264366, 88937665588967, 65598314320733]
  sl := ![(-338222203085299), (-343106123474258), (-489577679308594), (-351585677962404), (-350086368970277)]
  r := ![107103484863, 80999412985, 135534135048, 85859107478, 84583056776]
  C := ![![468390703744032, (-294644478260834), 16730053096400, (-115228790215108), (-537269321251468)],
    ![59967811056818, (-37723174819747), 2141939741835, (-184572123457346), (-807078248847207)],
    ![54118864563840, (-34043853744364), 210236281901627, (-282417361914642), (-1684108844347316)],
    ![101425642815642, (-199507251745133), 11328116292945, (-127551355671266), (-579117466674068)],
    ![86059986402261, (-54136641888789), 3073904179730, (-173259737245799), (-1015432100347417)]]
  y0 := 134766935603514
  hy := 44888253202
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((134107050722810 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((134811823856716 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((134186018972976 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 134146534847893 39484125083 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((134247712918416 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 134216865945696 30846972720 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((134324830350216 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 134286271634316 38558715900 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((134385078343808 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 134354954347012 30123996796 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((134460388335798 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 134422733339803 37654995995 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((134519224267038 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 134489806301418 29417965620 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((134592769181088 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 134555996724063 36772457025 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((134650226145188 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 134621497663138 28728482050 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((134722047350312 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 134686136747750 35910602562 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 134766935603514 44888253202 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0130
#print axioms Run.R_T1b_0130.cover
