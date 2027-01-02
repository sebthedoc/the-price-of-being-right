import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0090

def b0 : BoxData 4 where
  v0 := ![80815439992518, 50026552410874, 70811423524436, 48823763018619]
  sl := ![(-382957793024017), (-301303050301821), (-356935654182771), (-309248221654288)]
  r := ![41026467948, 43638014520, 41742066420, 42302732676]
  C := ![![(-55839036614272), (-224149434374569), (-95135206729608), (-552732352886785)],
    ![(-7564032695806), (-30363590655542), (-151636937170393), (-881005507298196)],
    ![(-37198149682482), (-370159188304119), (-103471762048077), (-601167459032553)],
    ![(-11469604779912), (-46041364246246), (-137348999643682), (-1047248617281202)]]
  y0 := 149088380283216
  hy := 39655339413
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
  v0 := ![80719326348540, 49950959444259, 70721854363850, 48746182608425]
  sl := ![(-383041327477050), (-301151995530731), (-356905784515289), (-309046211013673)]
  r := ![22981777492, 24455457456, 23384679123, 23687116467]
  C := ![![(-55750920119602), (-224037082183463), (-95055755341386), (-553083378154551)],
    ![(-7554037912252), (-30356173654777), (-151459959106719), (-881272107480920)],
    ![(-37139082025935), (-370111352772823), (-103361751812208), (-601411946693330)],
    ![(-11457958310847), (-46044218503209), (-137174873666828), (-1047430346176250)]]
  y0 := 149159016356545
  hy := 30980733916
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
  v0 := ![80624456820792, 49876398266004, 70633471078551, 48669672664763]
  sl := ![(-383123649872151), (-301003074638356), (-356876426750368), (-308847072968758)]
  r := ![38896450286, 41378304428, 39569317221, 40099743188]
  C := ![![(-55664010053960), (-223926220171765), (-94977233454403), (-553429771460816)],
    ![(-7544166593040), (-30348814393499), (-151285264000250), (-881535143063969)],
    ![(-37080837164067), (-370064210679792), (-103253122867819), (-601653155319437)],
    ![(-11446451612148), (-46046999513735), (-137003037517303), (-1047609613691690)]]
  y0 := 149228723007856
  hy := 38725917395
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
  v0 := ![80530555461364, 49802650054823, 70546015595389, 48594008222139]
  sl := ![(-383205004211989), (-300855847627354), (-356847490761036), (-308650218580830)]
  r := ![21827720816, 23231156717, 22207435612, 22494612242]
  C := ![![(-55578051219030), (-223816524523686), (-94899416226470), (-553772543744470)],
    ![(-7534390251424), (-30341492792420), (-151112344009724), (-881795383585440)],
    ![(-37023243487741), (-370017622044919), (-103145560836672), (-601891791032347)],
    ![(-11435051602359), (-46049716592305), (-136832990103761), (-1047786945622091)]]
  y0 := 149297703548215
  hy := 30254622964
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
  v0 := ![80437870113664, 49729907569645, 70459717780504, 48519386634297]
  sl := ![(-383285180208402), (-300710696457322), (-356819048321777), (-308456157998443)]
  r := ![36880803935, 39239603362, 37513683703, 38015603603]
  C := ![![(-55493268157313), (-223708283458342), (-94822512510616), (-554110793574643)],
    ![(-7524734910809), (-30334229470938), (-150941655827957), (-882052146476670)],
    ![(-36966450880403), (-369971707061113), (-103039351165339), (-602127228354658)],
    ![(-11423788749276), (-46052363765034), (-136665179011670), (-1047961878139650)]]
  y0 := 149365776449884
  hy := 37818278705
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
  v0 := ![80321986183067, 49639028800746, 70351855162775, 48426175607996]
  sl := ![(-383385249335219), (-300529450505719), (-356783652448646), (-308213865961982)]
  r := ![105940138285, 112504064545, 107772329502, 109501570786]
  C := ![![(-55387351758470), (-223572997730959), (-94726228752077), (-554533588917188)],
    ![(-7512655098224), (-30325097118799), (-150728234994381), (-882373025968845)],
    ![(-36895520386791), (-369914397738134), (-102906501325662), (-602421443931699)],
    ![(-11409692245842), (-46055624932465), (-136455413620910), (-1048180452090432)]]
  y0 := 149450867576970
  hy := 47272848381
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
  v0 := ![80207279621237, 49549150592405, 70245126621952, 48334007588873]
  sl := ![(-383484110877104), (-300350302874049), (-356748796715897), (-307974407233609)]
  r := ![35003842867, 37248901438, 35598434173, 36074173240]
  C := ![![(-55282606864933), (-223439138219774), (-94630779502330), (-554951961869700)],
    ![(-7500689516504), (-30316001662447), (-150516971115021), (-882690482465157)],
    ![(-36825394482742), (-369857777354826), (-102774939540940), (-602712506747127)],
    ![(-11395722966810), (-46058799747203), (-136247831702505), (-1048396649675283)]]
  y0 := 149535072338148
  hy := 36931912797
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
  v0 := ![80094053386376, 49460507501621, 70139812601692, 48243122489935]
  sl := ![(-383581510322120), (-300173716773257), (-356714566291058), (-307738400139648)]
  r := ![79026753022, 84007480472, 80359768093, 81587449270]
  C := ![![(-55179306635442), (-223307056506724), (-94536422019771), (-555364812367499)],
    ![(-7488870099424), (-30306969051136), (-150308422600313), (-883003683989852)],
    ![(-36756255194444), (-369801991296059), (-102645015599790), (-602999654642251)],
    ![(-11381918372305), (-46061881601945), (-136042979668093), (-1048609906237936)]]
  y0 := 149618169141941
  hy := 46164890996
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
  v0 := ![79981978308146, 49372839067043, 70035605526772, 48153252656698]
  sl := ![(-383677737288348), (-299999169147673), (-356680854943271), (-307505144797932)]
  r := ![33225011902, 35361925430, 33783799991, 34234803857]
  C := ![![(-55077147350071), (-223176366693142), (-94442887033455), (-555773345441024)],
    ![(-7477162808162), (-30297974913122), (-150101983577659), (-883313547379568)],
    ![(-36687898414573), (-369746873333726), (-102516354043675), (-603283728811541)],
    ![(-11368238882890), (-46064881201219), (-135840260168189), (-1048820847930410)]]
  y0 := 149700400354027
  hy := 36066321090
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
  v0 := ![79871350364602, 49286374127492, 69932779229726, 48064632085034]
  sl := ![(-383772543951797), (-299827111560306), (-356647745179059), (-307275243843661)]
  r := ![74023052163, 78702330035, 75257342207, 76401390800]
  C := ![![(-54976395486886), (-223047412060566), (-94350426470468), (-556176486850875)],
    ![(-7465598873626), (-30289044843651), (-149898199635469), (-883619260424026)],
    ![(-36620501649945), (-369692565103488), (-102389296844533), (-603563985245453)],
    ![(-11354721164095), (-46067792329617), (-135640206802858), (-1049028923655038)]]
  y0 := 149781549576479
  hy := 45082901362
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((149048724943803 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((149826632477841 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((149128035622629 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 149088380283216 39655339413 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((149189997090461 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 149159016356545 30980733916 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((149267448925251 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 149228723007856 38725917395 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((149327958171179 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 149297703548215 30254622964 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((149403594728589 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 149365776449884 37818278705 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((149498140425351 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 149450867576970 47272848381 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((149572004250945 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 149535072338148 36931912797 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((149664334032937 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 149618169141941 46164890996 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((149736466675117 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 149700400354027 36066321090 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 149781549576479 45082901362 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0090
#print axioms Run.R_T1a_0090.cover
