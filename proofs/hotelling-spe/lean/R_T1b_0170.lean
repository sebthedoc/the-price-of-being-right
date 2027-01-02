import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0170

def b0 : BoxData 5 where
  v0 := ![96689766130350, 63644271096271, 190320868862778, 86151574397413, 62857164243166]
  sl := ![(-347561482866505), (-335564516994486), (-487350569052686), (-353333813109194), (-343498212189810)]
  r := ![62227347332, 47821583323, 81141449393, 49927083777, 49496606413]
  C := ![![477536446195878, (-297794372666723), 13174267143446, (-112072922883238), (-537567572931908)],
    ![61553336822855, (-38385001753744), 1698132382009, (-179698022512665), (-819619532234590)],
    ![56171932406123, (-35029128154750), 214614333546533, (-281602505780882), (-1746147242837359)],
    ![105314338234072, (-200598072335456), 8874353701657, (-123878883688913), (-581805432641955)],
    ![89037635648476, (-55524362722233), 2456368738341, (-167790743766706), (-1021217339287536)]]
  y0 := 136991926756106
  hy := 39313650156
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
  v0 := ![96603260924418, 63560816013593, 190199630659566, 86063662489303, 62771731517377]
  sl := ![(-347853060737025), (-335330170138226), (-487282271307597), (-353389226843626), (-343294738902466)]
  r := ![27497288335, 21213049051, 35718316273, 22065140116, 21871960875]
  C := ![![477827433018128, (-297893306615290), 13059203505183, (-111970075204248), (-537556949614479)],
    ![61605290775397, (-38406760487071), 1683695773075, (-179543903362070), (-820016874313192)],
    ![56239015781244, (-35061248505648), 214755767895905, (-281576032565156), (-1748161616248645)],
    ![105442421332825, (-200635459887926), 8795562850347, (-123760629226982), (-581876820151303)],
    ![89135402621749, (-55569935898742), 2436104086786, (-167616834370199), (-1021387620115458)]]
  y0 := 137061954195446
  hy := 30713789184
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
  v0 := ![96517822848971, 63478516159264, 190080004340602, 85976893799070, 62687472505135]
  sl := ![(-348140643207928), (-335099083033590), (-487214977611804), (-353443931010253), (-343094171031181)]
  r := ![46839857686, 36125061670, 61000363997, 37587409325, 37274788202]
  C := ![![478114766875040, (-297990917209613), 12945467453206, (-111868375708035), (-537545254933431)],
    ![61656678441289, (-38428284240005), 1669420355392, (-179391774649716), (-820409168847447)],
    ![56305360393090, (-35093009356350), 214895567635155, (-281549866065095), (-1750153340899460)],
    ![105569155706399, (-200672533204982), 8717714525273, (-123643777563398), (-581946472520386)],
    ![89232119409778, (-55615017459662), 2416054842125, (-167445111414772), (-1021554944467667)]]
  y0 := 137131060221110
  hy := 38392236480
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
  v0 := ![96433205266453, 63397129425804, 189961640380870, 85891015725558, 62604139639243]
  sl := ![(-348425073106690), (-334870575081927), (-487148487761002), (-353498084079777), (-342895915149104)]
  r := ![26099955508, 20149490102, 33965297305, 20943994652, 20766168930]
  C := ![![478399278535141, (-298087489094885), 12832734068613, (-111767535534536), (-537532496544438)],
    ![61707645076453, (-38449633609653), 1655265454604, (-179241194454224), (-820797555723128)],
    ![56371154328606, (-35124500819999), 215034133251065, (-281523932126266), (-1752128103431896)],
    ![105694898722818, (-200709393679769), 8640584957073, (-123527993870607), (-582014620647990)],
    ![89328059200618, (-55659734593173), 2396164208476, (-167275078062769), (-1021719824865288)]]
  y0 := 137199446392340
  hy := 29993934750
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
  v0 := ![96349633345586, 63316867976807, 189844849666308, 85806254726232, 62521950453355]
  sl := ![(-348705605944461), (-334645241206552), (-487082972903852), (-353551542501868), (-342700484771343)]
  r := ![44376167657, 34248918211, 57894268563, 35610376658, 35323063335]
  C := ![![478680212226641, (-298182768121059), 12721306650309, (-111667827598118), (-537518748793705)],
    ![61758052072222, (-38470750305301), 1641269261752, (-179092560759803), (-821181008583258)],
    ![56436219178911, (-35155637578532), 215171092986721, (-281498301075130), (-1754080587047621)],
    ![105819307531398, (-200745937764162), 8564380326850, (-123413588654736), (-582081112266099)],
    ![89422960867413, (-55703965453248), 2376486175356, (-167107185670370), (-1021881851326193)]]
  y0 := 137266932745527
  hy := 37492418437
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
  v0 := ![96266865770534, 63237495749874, 189729290973293, 85722364034336, 62440663506345]
  sl := ![(-348983063931995), (-334422417923333), (-487018238220508), (-353604461190580), (-342507301872441)]
  r := ![24775778667, 19140741452, 32300010131, 19881605731, 19717952087]
  C := ![![478958380481437, (-298277032208422), 12610866683194, (-111568968444892), (-537504011531416)],
    ![61808042081443, (-38491693871469), 1627391878716, (-178945441713848), (-821560641552554)],
    ![56500739577483, (-35186508067387), 215306839320677, (-281472900159029), (-1756016368455239)],
    ![105942733317151, (-200782265659567), 8488881513388, (-123300233894859), (-582146167814827)],
    ![89517092763533, (-55747834988488), 2356964965460, (-166940948348243), (-1022041519862779)]]
  y0 := 137333716115867
  hy := 29290951903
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
  v0 := ![96185122723461, 63159219704326, 189615267835493, 85639564856525, 62360491034508]
  sl := ![(-349256720869749), (-334202685520952), (-486954450431738), (-353656699918392), (-342316867023516)]
  r := ![42047791957, 32475045573, 54952973137, 33742294985, 33478612037]
  C := ![![479233044637518, (-298370033351188), 12501711109696, (-111471225384997), (-537488362534944)],
    ![61857479314715, (-38512407215392), 1613670728719, (-178800226071916), (-821935451342179)],
    ![56564540738050, (-35217028740729), 215441008185099, (-281447798147745), (-1757930237878034)],
    ![106064839911048, (-200818275560990), 8414290263714, (-123188233386453), (-582209641954132)],
    ![89610198966001, (-55791223817455), 2337653533059, (-166776807245879), (-1022198433175786)]]
  y0 := 137399620757648
  hy := 36613689878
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
  v0 := ![96104168107243, 63081809663337, 189502447130658, 85557616127585, 62281197563382]
  sl := ![(-349527378853362), (-333985397170112), (-486891419941563), (-353708410114337), (-342128617166045)]
  r := ![23519741370, 18183636705, 30717635790, 18874184150, 18723906130]
  C := ![![479504999345279, (-298462042892980), 12393527726937, (-111374320314198), (-537471794366493)],
    ![61906503838748, (-38532948831197), 1600066678869, (-178656491834416), (-822306526903701)],
    ![56627803872758, (-35247286371328), 215573984184284, (-281422923682867), (-1759827663776947)],
    ![106185972353332, (-200854066444695), 8340392022455, (-123077265812256), (-582271745137140)],
    ![89702543026514, (-55834254660420), 2318497107838, (-166614287204077), (-1022353071351453)]]
  y0 := 137464838892742
  hy := 28604445216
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
  v0 := ![96024217220571, 63005467514866, 189391125215676, 85476733923793, 62202990165537]
  sl := ![(-349794329515427), (-333771118902309), (-486829309167647), (-353759454801318), (-341943040275552)]
  r := ![39844917265, 30795816101, 52164638373, 31975199256, 31733514311]
  C := ![![479773522685713, (-298552818824162), 12286607233134, (-111278515029985), (-537454387918416)],
    ![61954982639689, (-38553262805621), 1586616396770, (-178514618737550), (-822672887507481)],
    ![56690357760807, (-35277199156166), 215705410801490, (-281398344005561), (-1761703541609782)],
    ![106305801064729, (-200889538242084), 8267384187988, (-122967628385129), (-582332338635402)],
    ![89793874149579, (-55876810563513), 2299547622890, (-166453819385472), (-1022505049338563)]]
  y0 := 137529198894478
  hy := 35755556520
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
  v0 := ![95945039083417, 62929968812771, 189280976874620, 85396682751567, 62125639178297]
  sl := ![(-350058355326719), (-333559220097141), (-486767933582728), (-353809981993979), (-341759587839762)]
  r := ![22330286765, 17276007242, 29214723610, 17919984696, 17781795413]
  C := ![![480039391778825, (-298642626057671), 12180643645409, (-111183536718900), (-537436128956332)],
    ![62003053217163, (-38573406585971), 1573281503768, (-178374194422631), (-823035597505150)],
    ![56752380226944, (-35306852221425), 215835664899512, (-281373989142527), (-1763563233266238)],
    ![106424664983335, (-200924788674929), 8195056689281, (-122859006387721), (-582391623365764)],
    ![89884451121672, (-55919012032030), 2280751303178, (-166294939145708), (-1022654831857888)]]
  y0 := 137592888479529
  hy := 27934028531
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((136952613105950 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((137620822508060 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((137031240406262 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 136991926756106 39313650156 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((137092667984630 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 137061954195446 30713789184 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((137169452457590 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 137131060221110 38392236480 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((137229440327090 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 137199446392340 29993934750 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((137304425163964 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 137266932745527 37492418437 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((137363007067770 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 137333716115867 29290951903 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((137436234447526 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 137399620757648 36613689878 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((137493443337958 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 137464838892742 28604445216 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((137564954450998 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 137529198894478 35755556520 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 137592888479529 27934028531 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0170
#print axioms Run.R_T1b_0170.cover
