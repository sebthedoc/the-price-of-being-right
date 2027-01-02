import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0060

def b0 : BoxData 4 where
  v0 := ![83936799735935, 52511642652770, 73735397539138, 51380746305374]
  sl := ![(-380172445185125), (-306311825036497), (-357977652755011), (-315956510809168)]
  r := ![29655290772, 31495754393, 30253318480, 30638927931]
  C := ![![(-58737945778737), (-227818754025201), (-97659832981266), (-541281542559213)],
    ![(-7885219958438), (-30583313092239), (-157379893200969), (-872281149364301)],
    ![(-39149826987413), (-371755727076618), (-107020012781116), (-593160522955030)],
    ![(-11841718451272), (-45928837097033), (-143023886714803), (-1041282567090785)]]
  y0 := 146785859638671
  hy := 35373744818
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
  v0 := ![83829286843440, 52425053651565, 73634179845650, 51291438622334]
  sl := ![(-380270724737069), (-306135843756574), (-357939362244199), (-315720523687442)]
  r := ![63282775362, 67147563105, 64544337518, 65476517235]
  C := ![![(-58636868325196), (-227691679267908), (-97574692798129), (-541677668747590)],
    ![(-7874270076278), (-30576424490024), (-157182233192977), (-872583896530026)],
    ![(-39081488713908), (-371699286920319), (-106898607121707), (-593438591888258)],
    ![(-11829098853924), (-45933342949672), (-142827770436015), (-1041490256453222)]]
  y0 := 146865450564511
  hy := 44217181022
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
  v0 := ![83722866539310, 52339415576372, 73534027138673, 51203126875614]
  sl := ![(-380367841013129), (-305961902502343), (-357901634663046), (-315487291213886)]
  r := ![28156281367, 29907591298, 28718694527, 29084191905]
  C := ![![(-58536905921593), (-227565945820456), (-97490288412870), (-542069644661335)],
    ![(-7863423312974), (-30569558391085), (-156986570818063), (-872883402494023)],
    ![(-39013925674340), (-371643526189108), (-106778376616879), (-593713667407566)],
    ![(-11816593627688), (-45937759485659), (-142633692940061), (-1041695673030064)]]
  y0 := 146944212418206
  hy := 34544672673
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
  v0 := ![83617819880309, 52254952005591, 73435202557755, 51116041065847]
  sl := ![(-380463543224431), (-305790451010451), (-357864563079503), (-315257415903425)]
  r := ![47919159942, 50890370341, 48868130756, 49516737361]
  C := ![![(-58438319347991), (-227441883840842), (-97406847391819), (-542456439881538)],
    ![(-7852708616732), (-30562734537371), (-156793423251047), (-873178882707026)],
    ![(-38947313239502), (-371588588037311), (-106659641003115), (-593985029664890)],
    ![(-11804236274432), (-45942076457944), (-142442165191134), (-1041898280803001)]]
  y0 := 147021937931720
  hy := 43180840841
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
  v0 := ![83513841460235, 52171414843624, 73337417455628, 51029924849942]
  sl := ![(-380558115186014), (-305620981417662), (-357828033307409), (-315030216313513)]
  r := ![26735225663, 28403267493, 27265012705, 27612110922]
  C := ![![(-58340818835219), (-227319130783279), (-97324131691250), (-542839183621219)],
    ![(-7842095131249), (-30555934667123), (-156602229363965), (-873471202505890)],
    ![(-38881454758736), (-371534308739951), (-106542057227107), (-594253474050648)],
    ![(-11791991333362), (-45946307810229), (-142252628790740), (-1042098675130276)]]
  y0 := 147098853804467
  hy := 33735031906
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
  v0 := ![83411205859974, 52089022228319, 73240928765049, 50945002569685]
  sl := ![(-380651312596140), (-305453932129681), (-357792135589291), (-314806279678805)]
  r := ![45419911851, 48243939818, 46312030082, 46925827280]
  C := ![![(-58244658799137), (-227198009006728), (-97242364170040), (-543216869681422)],
    ![(-7831611171214), (-30549178278320), (-156413494456417), (-873759596033399)],
    ![(-38816521248503), (-371480827754082), (-106425937887609), (-594518297921308)],
    ![(-11779891595696), (-45950443732307), (-142065582732769), (-1042296332932861)]]
  y0 := 147174757626255
  hy := 42168789882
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
  v0 := ![83309614656898, 52007532190410, 73145454674826, 50861024308272]
  sl := ![(-380743411759826), (-305288808547708), (-357756759481008), (-314584942457939)]
  r := ![25387962015, 26976800597, 25887153571, 26216854645]
  C := ![![(-58149556659557), (-227078164583629), (-97161311408092), (-543590600634152)],
    ![(-7821226534086), (-30542447237404), (-156226670157596), (-874044907744709)],
    ![(-38752321082730), (-371427985800238), (-106310947393920), (-594780277358770)],
    ![(-11767902326761), (-45954497589815), (-141880481671108), (-1042491834862994)]]
  y0 := 147249870783232
  hy := 32944367095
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
  v0 := ![83209336102406, 51927157564239, 73051246058434, 50778208894074]
  sl := ![(-380834174683082), (-305126038052163), (-357721992498005), (-314366777021007)]
  r := ![43046241996, 45724859907, 43883069707, 44461470590]
  C := ![![(-58055760629221), (-226959912259724), (-97081191637633), (-543959393928433)],
    ![(-7810968913573), (-30535760794005), (-156042250158358), (-874326390019984)],
    ![(-38689021037642), (-371375918742119), (-106197391357123), (-595038726502489)],
    ![(-11756055620218), (-45958459990311), (-141697812909352), (-1042684670457018)]]
  y0 := 147323995609195
  hy := 41180458868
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
  v0 := ![83110078602388, 51847662347998, 72958027776593, 50696312665377]
  sl := ![(-380923870374630), (-304965138924459), (-357687727795021), (-314151137207272)]
  r := ![24109599426, 25624051922, 24580639107, 24894293523]
  C := ![![(-57962995128647), (-226842906516424), (-97001775999829), (-544324326131552)],
    ![(-7800808748942), (-30529100952450), (-155859698566002), (-874604866957854)],
    ![(-38626434371794), (-371324471607931), (-106084941503774), (-595294402618450)],
    ![(-11744317455091), (-45962343744511), (-141517043850913), (-1042875406051019)]]
  y0 := 147397348301553
  hy := 32172233490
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
  v0 := ![83012104221985, 51769254205903, 72866044787434, 50615549078540]
  sl := ![(-381012266974247), (-304806527816125), (-357654050254808), (-313938580925287)]
  r := ![40809398871, 43355531685, 41596481830, 42143959776]
  C := ![![(-57871502324202), (-226727454667559), (-96923278180571), (-544684437782222)],
    ![(-7790773125293), (-30522486710207), (-155679497723453), (-874879608732790)],
    ![(-38564723731989), (-371273776768609), (-105973896604673), (-595546636218481)],
    ![(-11732719240439), (-45966139859501), (-141338650382577), (-1043063543481576)]]
  y0 := 147469735826905
  hy := 40215291862
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((146750485893853 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((147509951118767 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((146821233383489 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 146785859638671 35373744818 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((146909667745533 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 146865450564511 44217181022 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((146978757090879 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 146944212418206 34544672673 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((147065118772561 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 147021937931720 43180840841 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((147132588836373 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 147098853804467 33735031906 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((147216926416137 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 147174757626255 42168789882 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((147282815150327 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 147249870783232 32944367095 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((147365176068063 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 147323995609195 41180458868 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((147429520535043 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 147397348301553 32172233490 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 147469735826905 40215291862 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0060
#print axioms Run.R_T1a_0060.cover
