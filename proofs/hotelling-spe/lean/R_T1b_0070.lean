import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0070

def b0 : BoxData 5 where
  v0 := ![105482923218690, 72877557068923, 203338410511776, 95438612321570, 72259772525823]
  sl := ![(-315879316593574), (-361621874667349), (-495271094311993), (-347600381054169), (-366561667864169)]
  r := ![24590039335, 18429239097, 29024140895, 19808043140, 19328353603]
  C := ![![447786108561482, (-287303180774925), 24311633611286, (-121729517307288), (-531913266545107)],
    ![56807283722583, (-36448011656978), 3084235624800, (-195794452545039), (-777946775782799)],
    ![49933130647089, (-32037499571045), 200728089665706, (-284038064697527), (-1551386776837022)],
    ![93711551365297, (-197748586053989), 16733511819560, (-135456945702276), (-569663497058584)],
    ![80114794248846, (-51402298496408), 4349669378710, (-185629343972770), (-999082144079908)]]
  y0 := 129532453141909
  hy := 31418196621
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
  v0 := ![105403553683241, 72786770009429, 203214036012093, 95351307740257, 72167741626776]
  sl := ![(-316182931665110), (-361364290991178), (-495189887240645), (-347652910434414), (-366329867953636)]
  r := ![41502323072, 31093817032, 49084986153, 33427517623, 32629976896]
  C := ![![448054569729330, (-287400628002314), 24216652876921, (-121650937040958), (-532027010867662)],
    ![56843993547625, (-36462075263770), 3072329472529, (-195645836633624), (-778338840408261)],
    ![49983247599312, (-32061310653110), 200849833383087, (-284019769438917), (-1553070033473216)],
    ![93801861274582, (-197764199561816), 16663801347825, (-135357836130073), (-569819641872614)],
    ![80184509230186, (-51433641939495), 4333848056291, (-185467530987167), (-999327430151148)]]
  y0 := 129603144084306
  hy := 39272745776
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
  v0 := ![105304234540871, 72673377113154, 203058596543257, 95242158454748, 72052784815614]
  sl := ![(-316562413780489), (-361042606949388), (-495088544375591), (-347718619658724), (-366040477386594)]
  r := ![94291871331, 70292285325, 111991376012, 75879759515, 74034825282]
  C := ![![448390555273457, (-287522529084125), 24097641623833, (-121552342991880), (-532167656721413)],
    ![56890127805382, (-36479790294751), 3057419242366, (-195459935957944), (-778828923914523)],
    ![50046150206016, (-32091210461340), 201002252933754, (-283996741573336), (-1555177966553364)],
    ![93915294488532, (-197784045024906), 16576541153503, (-135233633332565), (-570013749045779)],
    ![80272076924642, (-51473052455650), 4314024279461, (-185265047063772), (-999633124020056)]]
  y0 := 129691507762302
  hy := 49090932220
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
  v0 := ![105205832703193, 72561264756625, 202904807526519, 95134125825871, 71939114844008]
  sl := ![(-316937901138115), (-360724596856238), (-494988438807925), (-347783696663849), (-365754494406900)]
  r := ![39381438638, 29523935657, 46665171487, 31714362236, 30968822056]
  C := ![![448723486819681, (-287643259663561), 23979557908932, (-121454373366289), (-532305155697694)],
    ![56936050745701, (-36497468284838), 3042633974074, (-195275829637340), (-779313907747786)],
    ![50108677563622, (-32120947031290), 201153347981013, (-283973780939650), (-1557268183191434)],
    ![94028142513403, (-197804042363059), 16490056099398, (-135110379985781), (-570204658463967)],
    ![80359195325413, (-51512304495511), 4294355063690, (-185064435103798), (-999934632645278)]]
  y0 := 129778950985318
  hy := 38352290796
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
  v0 := ![105108611276050, 72450724366136, 202753072509958, 95027494851467, 71827027568771]
  sl := ![(-317308405362611), (-360411085952595), (-494889827655889), (-347847968645106), (-365472657787727)]
  r := ![88237934550, 65843590211, 105006664393, 71002649218, 69309405440]
  C := ![![449052470815862, (-287762497086498), 23862723443339, (-121357300930871), (-532439201915686)],
    ![56981631080489, (-36515056732662), 3028013410891, (-195094008159264), (-779792517932354)],
    ![50170654736175, (-32150436364632), 201302712438955, (-283950955144767), (-1559335050357707)],
    ![94140086673884, (-197824125455918), 16404578233681, (-134988413771819), (-570391907984497)],
    ![80445617925694, (-51551284979917), 4274893598295, (-184866232310248), (-1000231196371100)]]
  y0 := 129865243639609
  hy := 47940363495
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
  v0 := ![105012290760651, 72341430008649, 202602947800891, 94921955211462, 71716192870390]
  sl := ![(-317675006910446), (-360101148459151), (-494792417112480), (-347911621520144), (-365194131978278)]
  r := ![37370763870, 28033780988, 44364294140, 30090459290, 29393060521]
  C := ![![449378449832223, (-287880584358224), 23746808194324, (-121260857154231), (-532570241260432)],
    ![57026991583160, (-36532601123354), 3013515738305, (-194913947031663), (-780266152561263)],
    ![50232252346835, (-32179758875032), 201450773636990, (-283928204593865), (-1561384466103512)],
    ![94251432266519, (-197844339713929), 16319862619402, (-134867391942838), (-570576083193319)],
    ![80531579957499, (-51590098070149), 4255584538045, (-184669869624307), (-1000523713302360)]]
  y0 := 129950637412084
  hy := 37453408980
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
  v0 := ![104917128593057, 72233665870756, 202454827363169, 94817785311992, 71606899306936]
  sl := ![(-318036740927478), (-359795588919494), (-494696457476758), (-347974486253327), (-364919636743869)]
  r := ![82618794160, 61709313365, 98507880352, 66476291441, 64920908581]
  C := ![![449700549562013, (-287997206135089), 23632127672146, (-121165310032974), (-532697982584392)],
    ![57072003013115, (-36550049654862), 2999179927675, (-194736125728231), (-780733567221762)],
    ![50293298430311, (-32208831964637), 201597133801568, (-283905595914274), (-1563410909512156)],
    ![94361865633613, (-197864619145983), 16236136468855, (-134747645582694), (-570756737924032)],
    ![80616838835427, (-51628632374718), 4236480097120, (-184475872552762), (-1000811446016479)]]
  y0 := 130034907582289
  hy := 46816761225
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
  v0 := ![104822851092158, 72127114288778, 202308278103879, 94714681980556, 71498825065836]
  sl := ![(-318394662422362), (-359493505280896), (-494601662943750), (-348036744681926), (-364648358550950)]
  r := ![35467001270, 26622435326, 42181316030, 28553567157, 27901344792]
  C := ![![450019693420604, (-288112698136025), 23518357641793, (-121070394748085), (-532822851154316)],
    ![57116787036676, (-36567447741930), 2984964979351, (-194560031066874), (-781196127061801)],
    ![50353961405403, (-32237735135712), 201742211822649, (-283883069729972), (-1565420165411571)],
    ![94471688704029, (-197885010417529), 16153159777609, (-134628837711933), (-570934436815814)],
    ![80701627253982, (-51666991271827), 4217525943381, (-184283683803828), (-1001095265458403)]]
  y0 := 130118299938220
  hy := 36575594706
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
  v0 := ![104729710133886, 72022052398778, 202163684633435, 94612917182130, 71392251595043]
  sl := ![(-318747829509255), (-359195681940951), (-494508277191225), (-348098231466426), (-364380998683558)]
  r := ![77398290536, 57864180887, 92456636633, 62271705291, 60842006862]
  C := ![![450335025985116, (-288226752177025), 23405807494944, (-120976374557817), (-532944569876996)],
    ![57161216465768, (-36584744294264), 2970909104500, (-194386131738206), (-781652616533926)],
    ![50414072263525, (-32266387187511), 201885618093666, (-283860691676802), (-1567406823168510)],
    ![94580592837321, (-197905447734249), 16071155008622, (-134511292903637), (-571108749072212)],
    ![80785706548718, (-51705065067785), 4198773328115, (-184093817416213), (-1001374455721992)]]
  y0 := 130200595026308
  hy := 45719493382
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
  v0 := ![104637437752487, 71918170582013, 202020624200188, 94512194729884, 71286865166146]
  sl := ![(-319097272330702), (-358901239921992), (-494416022179836), (-348159124453901), (-364116764999922)]
  r := ![33661973793, 25283823542, 40107444392, 27097025225, 26487245895]
  C := ![![450647451806382, (-288339696806772), 23294158746309, (-120882988397994), (-533063544304580)],
    ![57205411790393, (-36601984600670), 2956972103253, (-194213925664757), (-782104368653226)],
    ![50473797180880, (-32294866680116), 202027763200300, (-283838402661885), (-1569376556107225)],
    ![94688876488951, (-197925978867950), 15989887007679, (-134394679933435), (-571280219192632)],
    ![80869306785700, (-51742956286771), 4180168915677, (-183905727675302), (-1001649861490504)]]
  y0 := 130282032873894
  hy := 35718354204
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((129501034945288 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((130317751228098 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((129563871338530 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 129532453141909 31418196621 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((129642416830082 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 129603144084306 39272745776 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((129740598694522 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 129691507762302 49090932220 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((129817303276114 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 129778950985318 38352290796 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((129913184003104 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 129865243639609 47940363495 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((129988090821064 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 129950637412084 37453408980 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((130081724343514 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 130034907582289 46816761225 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((130154875532926 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 130118299938220 36575594706 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((130246314519690 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 130200595026308 45719493382 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 130282032873894 35718354204 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0070
#print axioms Run.R_T1b_0070.cover
