import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0000

def b0 : BoxData 4 where
  v0 := ![87142003179108, 55126895328825, 76770454164188, 54085356568311]
  sl := ![(-377165706513502), (-311680570014622), (-359203188796655), (-323164044376964)]
  r := ![33762668, 53745113, 37211097, 49104632]
  C := ![![(-61793266348048), (-231631405639103), (-100136726002208), (-529411420410626)],
    ![(-8207769619000), (-30766737645856), (-163267158524108), (-863174798612338)],
    ![(-41226272459515), (-373490132993592), (-110611070146728), (-584788080231694)],
    ![(-12211508838174), (-45774711782169), (-148891951302688), (-1035010563342252)]]
  y0 := 144403410583262
  hy := 62499999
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
  v0 := ![87141814746944, 55126739613184, 76770274706168, 54085195115550]
  sl := ![(-377165887651422), (-311680247148635), (-359203111804371), (-323163610516385)]
  r := ![33803390, 53791142, 37253193, 49148966]
  C := ![![(-61793084282695), (-231631180057963), (-100136583930543), (-529412121845742)],
    ![(-8207750881670), (-30766728096065), (-163266812740056), (-863175338791848)],
    ![(-41226148076682), (-373490027942905), (-110610860698432), (-584788577391042)],
    ![(-12211487460464), (-45774721937978), (-148891605104566), (-1035010936904165)]]
  y0 := 144403551208259
  hy := 78124998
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
  v0 := ![87141579206612, 55126544968861, 76770050383699, 54084993299904]
  sl := ![(-377166114073218), (-311679843567180), (-359203015564810), (-323163068192104)]
  r := ![33865377, 53860410, 37317168, 49215827]
  C := ![![(-61792856701297), (-231630898081636), (-100136406340271), (-529412998639486)],
    ![(-8207727459957), (-30766716158619), (-163266380509704), (-863176014015762)],
    ![(-41225992598454), (-373489896630011), (-110610598887637), (-584789198839699)],
    ![(-12211460738254), (-45774734632570), (-148891172356884), (-1035011403855962)]]
  y0 := 144403726989504
  hy := 97656247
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
  v0 := ![87141284781002, 55126301663812, 76769769980699, 54084741030825]
  sl := ![(-377166397099522), (-311679339091967), (-359202895266597), (-323162390289003)]
  r := ![33960212, 53965387, 37414901, 49317330]
  C := ![![(-61792572225006), (-231630545611376), (-100136184351353), (-529414094631433)],
    ![(-8207698182737), (-30766701236487), (-163265840221313), (-863176858044914)],
    ![(-41225798251158), (-373489732489617), (-110610271623479), (-584789975649697)],
    ![(-12211427335375), (-45774750500547), (-148890631422233), (-1035011987544782)]]
  y0 := 144403946716059
  hy := 122070308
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
  v0 := ![87140916748678, 55125997533056, 76769419477081, 54084425695221]
  sl := ![(-377166750880932), (-311678708500455), (-359202744895765), (-323161542913639)]
  r := ![34105851, 54125321, 37564816, 49472195]
  C := ![![(-61792216630353), (-231630105023786), (-100135906863519), (-529415464621010)],
    ![(-8207661586089), (-30766682583315), (-163265164860119), (-863177913080204)],
    ![(-41225555317800), (-373489527315254), (-110609862542240), (-584790946660913)],
    ![(-12211385581598), (-45774770335107), (-148889955253842), (-1035012717154362)]]
  y0 := 144404221374252
  hy := 152587885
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
  v0 := ![87140456707789, 55125617370477, 76768981347767, 54084031526879]
  sl := ![(-377167193105398), (-311677920264976), (-359202556935249), (-323160483699922)]
  r := ![34330175, 54369995, 37795495, 49709411]
  C := ![![(-61791772138147), (-231629554289660), (-100135560001090), (-529417177107426)],
    ![(-8207615840088), (-30766659266058), (-163264320657520), (-863179231872522)],
    ![(-41225251652293), (-373489270849065), (-110609351189063), (-584792160422934)],
    ![(-12211333389096), (-45774795127662), (-148889110043230), (-1035013629164081)]]
  y0 := 144404564696993
  hy := 190734856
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
  v0 := ![87139881655919, 55125142168605, 76768433686446, 54083538818269]
  sl := ![(-377167745882393), (-311676934976740), (-359202321989326), (-323159159691346)]
  r := ![34676722, 54745916, 38151577, 50074251]
  C := ![![(-61791216524623), (-231628865872570), (-100135126418936), (-529419317714583)],
    ![(-8207558657285), (-30766630118248), (-163263265402542), (-863180880360118)],
    ![(-41224872072269), (-373488950269088), (-110608711995048), (-584793677622339)],
    ![(-12211268148031), (-45774826117352), (-148888053529772), (-1035014769172708)]]
  y0 := 144404993850419
  hy := 238418570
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
  v0 := ![87139162839897, 55124548168378, 76767749110299, 54082922935345]
  sl := ![(-377168436848032), (-311675703375995), (-359202028314302), (-323157504694021)]
  r := ![35213197, 55325218, 38702443, 50636950]
  C := ![![(-61790522010428), (-231628005352093), (-100134584434807), (-529421993472178)],
    ![(-8207487178314), (-30766593681550), (-163261946331118), (-863182940965232)],
    ![(-41224397600144), (-373488549548424), (-110607912998554), (-584795574116715)],
    ![(-12211186596014), (-45774864852892), (-148886732887648), (-1035016194177987)]]
  y0 := 144405530292201
  hy := 298023212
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
  v0 := ![87138264318018, 55123805671395, 76766893390903, 54082153086127]
  sl := ![(-377169300546322), (-311674163889985), (-359201661232052), (-323155435968290)]
  r := ![36045202, 56220315, 39556310, 51506993]
  C := ![![(-61789653871917), (-231626929702881), (-100133906944592), (-529425338167062)],
    ![(-8207397828867), (-30766548132655), (-163260297487618), (-863185516714785)],
    ![(-41223804514529), (-373488048654328), (-110606914246726), (-584797944727063)],
    ![(-12211084654923), (-45774913269862), (-148885082084521), (-1035017975425986)]]
  y0 := 144406200844428
  hy := 372529015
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
  v0 := ![87137141162777, 55122877555325, 76765823742890, 54081190781535]
  sl := ![(-377170380155500), (-311672239555784), (-359201202397254), (-323152850093823)]
  r := ![37337442, 57606376, 40881923, 52855023]
  C := ![![(-61788568705394), (-231625585143526), (-100133060066110), (-529429519032372)],
    ![(-8207286140912), (-30766491191813), (-163258236426648), (-863188736391037)],
    ![(-41223063164603), (-373487422547226), (-110605665797236), (-584800907978089)],
    ![(-12210957226888), (-45774973787240), (-148883018579875), (-1035020201972548)]]
  y0 := 144407039034711
  hy := 465661268
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((144403348083263 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((144407504695979 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((144403473083261 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 144403410583262 62499999 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((144403629333257 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 144403551208259 78124998 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((144403824645751 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 144403726989504 97656247 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((144404068786367 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 144403946716059 122070308 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((144404373962137 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 144404221374252 152587885 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((144404755431849 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 144404564696993 190734856 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((144405232268989 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 144404993850419 238418570 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((144405828315413 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 144405530292201 298023212 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((144406573373443 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 144406200844428 372529015 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 144407039034711 465661268 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0000
#print axioms Run.R_T1a_0000.cover
