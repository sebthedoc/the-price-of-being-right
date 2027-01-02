import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0120

def b0 : BoxData 4 where
  v0 := ![77751050835780, 47642720749438, 67968620439683, 46382939508336]
  sl := ![(-385555475645410), (-296573500705585), (-356044286817006), (-302933157915537)]
  r := ![75187451077, 80026072603, 76313904516, 77492816202]
  C := ![![(-53062107726235), (-220584812760283), (-92552964784124), (-563881384018850)],
    ![(-7242513888482), (-30107898808829), (-145990492009148), (-889450930931519)],
    ![(-35343284453932), (-368669948284349), (-99943395973902), (-608907781363423)],
    ![(-11092806509484), (-46113973826764), (-131815249676143), (-1052990785927532)]]
  y0 := 151333043670948
  hy := 44455172957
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
  v0 := ![77642572086784, 47559310500776, 67868460625019, 46297747825158]
  sl := ![(-385644949129682), (-296409225591391), (-356014963114287), (-302714211475364)]
  r := ![31715617218, 33799856633, 32190120710, 32627176152]
  C := ![![(-52965012459061), (-220459268704494), (-92459718742866), (-564274504506325)],
    ![(-7231028913086), (-30098120856523), (-145790466680205), (-889747929868824)],
    ![(-35278664143079), (-368618534323856), (-99817721596467), (-609179826205592)],
    ![(-11079262764908), (-46115842393591), (-131620028311356), (-1053192206605628)]]
  y0 := 151412229447777
  hy := 34730603872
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
  v0 := ![77535496033682, 47477043038801, 67769626770836, 46213737435104]
  sl := ![(-385733099086766), (-296247277214983), (-355986162794018), (-302498394612417)]
  r := ![70437876880, 74980290302, 71478366581, 72576084306]
  C := ![![(-52869252162196), (-220335389808733), (-92367556925761), (-564662441954305)],
    ![(-7219685878111), (-30088420720799), (-145593018482170), (-890040963340795)],
    ![(-35214947011645), (-368567868999236), (-99693621951007), (-609448229353618)],
    ![(-11065880557984), (-46117639395394), (-131427375950704), (-1053390906500086)]]
  y0 := 151490373306489
  hy := 43413254840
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
  v0 := ![77429511284485, 47395676767840, 67671830288599, 46130661102574]
  sl := ![(-385820187654433), (-296087176759098), (-355957796585812), (-302285068361382)]
  r := ![30108252210, 32092114307, 30554148753, 30968557000]
  C := ![![(-52774545452724), (-220212814246234), (-92276215680035), (-565046328414324)],
    ![(-7208452060607), (-30078771896713), (-145397573550528), (-890330888513586)],
    ![(-35151945206211), (-368517801718714), (-99570738012377), (-609713776369904)],
    ![(-11052621462034), (-46119371679538), (-131236730740385), (-1053587468227034)]]
  y0 := 151567703166672
  hy := 33916605343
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
  v0 := ![77324897634724, 47315424204630, 67575328224355, 46048735303210]
  sl := ![(-385905990565840), (-295929339266115), (-355929934020098), (-302074784881081)]
  r := ![66023343103, 70292982735, 66986986887, 68010700605]
  C := ![![(-52681139532096), (-220091864086695), (-92185940395099), (-565425154201816)],
    ![(-7197357373613), (-30069201519294), (-145204648184701), (-890616944826648)],
    ![(-35089822567120), (-368468461505024), (-99449396010503), (-609975771072193)],
    ![(-11039520958567), (-46121036256531), (-131048594422849), (-1053781377487384)]]
  y0 := 151644015528693
  hy := 42395756678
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
  v0 := ![77221350828572, 47236049711056, 67479838809189, 45967718990119]
  sl := ![(-385990762893490), (-295773298266674), (-355902488842568), (-301866921850640)]
  r := ![28584615231, 30473071248, 29003761793, 29396787540]
  C := ![![(-52588759986116), (-219972186074649), (-92096472672633), (-565800024746900)],
    ![(-7186369799010), (-30059683381893), (-145013681609626), (-890899968938191)],
    ![(-35028395998562), (-368419701788056), (-99329244813942), (-610234980155977)],
    ![(-11026541413832), (-46122639519998), (-130862418307693), (-1053973202726715)]]
  y0 := 151719532970275
  hy := 33121684904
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
  v0 := ![77119144201347, 47157760640899, 67385613035874, 45887823323492]
  sl := ![(-386074286251259), (-295619458466973), (-355875528432412), (-301662017542173)]
  r := ![61916609868, 65931800567, 62809807806, 63765121863]
  C := ![![(-52497647991093), (-219854094682792), (-92008052730400), (-566169954047298)],
    ![(-7175518582869), (-30050244197301), (-144825178240338), (-891179218296098)],
    ![(-34967825299252), (-368371648301315), (-99210603316087), (-610490723948502)],
    ![(-11013717545676), (-46124178753825), (-130678692368668), (-1054162441919650)]]
  y0 := 151794056761309
  hy := 41402106130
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
  v0 := ![77017980474215, 47080327159592, 67292375792114, 45808813280788]
  sl := ![(-386156808852485), (-295467365394593), (-355848969431950), (-301459465801271)]
  r := ![27140242848, 28938018590, 27534368785, 27907205807]
  C := ![![(-52407535920046), (-219737245020992), (-91920427345734), (-566536021542919)],
    ![(-7164772398713), (-30040858064716), (-144638590102489), (-891455509557577)],
    ![(-34907932000813), (-368324158375057), (-99093128120525), (-610743750749657)],
    ![(-11001012499792), (-46125659921004), (-130496880771483), (-1054349649706192)]]
  y0 := 151867804262852
  hy := 32345395413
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
  v0 := ![76918126668957, 47003951587588, 67200372160781, 45730894842838]
  sl := ![(-386238118025775), (-295317413692916), (-355822877145726), (-301259791385857)]
  r := ![58093927086, 61871624948, 58922492286, 59814545740]
  C := ![![(-52318659076180), (-219621944145234), (-91833831658654), (-566897264357052)],
    ![(-7154159839427), (-30031551274524), (-144454409994883), (-891728117746397)],
    ![(-34848871964906), (-368277354543938), (-98977130941173), (-610993396997969)],
    ![(-10988460244936), (-46127080563005), (-130317461997252), (-1054534336034239)]]
  y0 := 151940581402531
  hy := 40431744266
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
  v0 := ![76819292327879, 46928409744188, 67109333527204, 45653838851921]
  sl := ![(-386318455324848), (-295169160547255), (-355797170998717), (-301062403846048)]
  r := ![25770913521, 27482501158, 26141629767, 26495404836]
  C := ![![(-52230756443393), (-219507855329898), (-91748017543024), (-567254736555235)],
    ![(-7143650257120), (-30022298238523), (-144272102460974), (-891997840012098)],
    ![(-34790471224505), (-368231097921718), (-98862275960302), (-611240393056057)],
    ![(-10976024692848), (-46128446234285), (-130139912767568), (-1054717042092444)]]
  y0 := 152012600447004
  hy := 31587300207
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((151288588497991 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((152044187747211 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((151377498843905 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 151333043670948 44455172957 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((151446960051649 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 151412229447777 34730603872 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((151533786561329 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 151490373306489 43413254840 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((151601619772015 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 151567703166672 33916605343 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((151686411285371 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 151644015528693 42395756678 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((151752654655179 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 151719532970275 33121684904 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((151835458867439 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 151794056761309 41402106130 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((151900149658265 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 151867804262852 32345395413 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((151981013146797 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 151940581402531 40431744266 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 152012600447004 31587300207 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0120
#print axioms Run.R_T1a_0120.cover
