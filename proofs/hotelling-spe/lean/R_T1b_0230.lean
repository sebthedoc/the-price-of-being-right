import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0230

def b0 : BoxData 5 where
  v0 := ![91699968206591, 59028184581449, 183510261827881, 81172765705020, 58117186797607]
  sl := ![(-363700052705526), (-322619698080720), (-483660511235994), (-356475991009415), (-332376140139263)]
  r := ![30527352940, 24020017711, 42054316428, 24522414685, 24503928436]
  C := ![![494192152023871, (-303313970487342), 6396429134526, (-105962364514622), (-535008579266438)],
    ![64655861051394, (-39682997494928), 836853907237, (-170961622071474), (-842379413128887)],
    ![60174092023464, (-36932279675753), 222974505302875, (-280064820018856), (-1866324720990758)],
    ![113062183150252, (-202976009848731), 4280454543258, (-116983587842915), (-584551061871121)],
    ![94910437163268, (-58251960130864), 1228445014668, (-157834427215513), (-1029652512093527)]]
  y0 := 140940637557826
  hy := 30879101262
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
  v0 := ![91610159925320, 58948578166094, 183390884980726, 81084767998243, 58035168009680]
  sl := ![(-363977497805816), (-322396622096235), (-483598376968797), (-356531300597444), (-332186598008322)]
  r := ![68030198615, 53327705031, 94332946603, 54644952077, 54623162252]
  C := ![![494489093271374, (-303409540077988), 6272053089858, (-105849480374408), (-534927316136884)],
    ![64713341687147, (-39706932883617), 820817931491, (-170807325363997), (-842787686366200)],
    ![60248322293486, (-36967277956736), 223129117452786, (-280037364510657), (-1868568455152042)],
    ![113207881574057, (-203022512167596), 4196862018328, (-116858442146781), (-584575841771623)],
    ![95020013477366, (-58302557082993), 1205224902305, (-157656744418364), (-1029779166051193)]]
  y0 := 141010115535665
  hy := 38598876577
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
  v0 := ![91521219761702, 58869855171344, 183272766729559, 80997673495804, 57954049616872]
  sl := ![(-364251794306666), (-322176021166414), (-483536979345260), (-356586022974713), (-331999229839838)]
  r := ![28962034097, 22808020131, 39980694371, 23266890560, 23255458401]
  C := ![![494783050834463, (-303504044701803), 6148804806843, (-105737600483625), (-534845650532544)],
    ![64770312906943, (-39730649444650), 804918460063, (-170654625272703), (-843192023483744)],
    ![60321902340881, (-37001957350172), 223282393774600, (-280010196724220), (-1870793557610553)],
    ![113352374124041, (-203068679765877), 4114046241098, (-116734481159624), (-584599556439558)],
    ![95128649494534, (-58352705978748), 1182189843193, (-157480835527613), (-1029903742116133)]]
  y0 := 141078869784567
  hy := 30155372325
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
  v0 := ![91433384209892, 58792220813696, 183156217357924, 80911711870979, 57874043415819]
  sl := ![(-364522227608692), (-321958470049176), (-483476476474226), (-356640013873500), (-331814521129582)]
  r := ![63684682938, 49977813033, 88487780262, 51161232402, 51158042398]
  C := ![![495073246133206, (-303597237285881), 6027014908687, (-105627025891390), (-534763840855010)],
    ![64826621191444, (-39754083360435), 789198397313, (-170503924459674), (-843591351928684)],
    ![60394633853034, (-37036224695810), 223433922214721, (-279983388877487), (-1872994023513544)],
    ![113495269181074, (-203114385416454), 4032228488038, (-116612035845684), (-584622171725163)],
    ![95236051652717, (-58402271578216), 1159402386694, (-157307166579888), (-1030025938368655)]]
  y0 := 141146719372298
  hy := 37694215406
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
  v0 := ![91346399468700, 58715446754282, 183040896389244, 80826632869281, 57794914420820]
  sl := ![(-364789593636399), (-321743328593399), (-483416688512738), (-356693430537685), (-331631925751465)]
  r := ![27474326953, 21652344102, 38000181735, 22072636053, 22066279032]
  C := ![![495360520723597, (-303689391268956), 5906334310374, (-105517440548121), (-534681691082518)],
    ![64882427277026, (-39777301620706), 773612935094, (-170354784161918), (-843986827971336)],
    ![60466724399441, (-37070178095885), 223584136182155, (-279956863454202), (-1875176124031928)],
    ![113636972409666, (-203159756838872), 3951173392297, (-116490753695250), (-584643781251070)],
    ![95342525722656, (-58451395271595), 1136797963009, (-157135234072966), (-1030146136606908)]]
  y0 := 141213862193489
  hy := 29448605785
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
  v0 := ![91260496768564, 58639733174585, 182927106773527, 80742660837972, 57716869275305]
  sl := ![(-365053195855839), (-321531157494188), (-483357769518826), (-356746132198853), (-331451917035340)]
  r := ![59649858585, 46862990788, 83046664708, 47926052177, 47938532898]
  C := ![![495644113945566, (-303780265763785), 5787086559293, (-105409139108409), (-534599458949908)],
    ![64937580918090, (-39800241815282), 758204104821, (-170207597595056), (-844377402550253)],
    ![60537979834293, (-37103726414642), 223732632002957, (-279930690880766), (-1877333972907319)],
    ![113777100090548, (-203204669207191), 3871097442745, (-116370958352702), (-584664355127825)],
    ![95447784238098, (-58499944711536), 1114437907638, (-156965493398339), (-1030264045310541)]]
  y0 := 141280121556505
  hy := 36810757231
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
  v0 := ![91175427830581, 58564857429606, 182814516110533, 80659551303942, 57639678793415]
  sl := ![(-365313810093495), (-321321332588616), (-483299544449638), (-356798272401159), (-331273962947781)]
  r := ![26070124943, 20562839350, 36129829333, 20946242473, 20945435070]
  C := ![![495924848421550, (-303870127445166), 5668929673831, (-105301811805751), (-534516945300705)],
    ![64992239684910, (-39822969586741), 742927960338, (-170061936170548), (-844764206579268)],
    ![60608603662554, (-37136965767762), 223879834557251, (-279904795397050), (-1879473722368777)],
    ![113916050363048, (-203249248225180), 3791770201747, (-116252304774735), (-584683979770638)],
    ![95552127113472, (-58548058513387), 1092258818076, (-156797452335492), (-1030380032672577)]]
  y0 := 141345690717822
  hy := 28758404086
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
  v0 := ![91091418731430, 58491014794429, 182703420191547, 80577523410568, 57563544595138]
  sl := ![(-365570757408696), (-321114400868728), (-483242163425591), (-356849713793045), (-331098524978210)]
  r := ![55901053537, 43964937142, 77978647727, 44919709756, 44945329900]
  C := ![![496201981013386, (-303958741452939), 5552180257352, (-105195747015872), (-534434406969315)],
    ![65046256546223, (-39845423905072), 727825674281, (-169918183876952), (-845146213995612)],
    ![60678405831821, (-37169807005493), 224025348406439, (-279879245679515), (-1881589602873261)],
    ![114053447283983, (-203293371441260), 3713403463810, (-116135109434098), (-584702629290371)],
    ![95655272875273, (-58595607170140), 1070320832829, (-156631555865207), (-1030493817179232)]]
  y0 := 141410397127015
  hy := 35948005107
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
  v0 := ![91008226605583, 58417988168085, 182593494498595, 80496338334509, 57488243144276]
  sl := ![(-365824794042148), (-320909753733660), (-483185456060410), (-356900606298120), (-330925084788829)]
  r := ![24739952708, 19529732178, 34353399396, 19879182202, 19883279647]
  C := ![![496476315801176, (-304046367861201), 5436503319575, (-105090641167952), (-534351642085044)],
    ![65099785946157, (-39867669082119), 712854150613, (-169775922073138), (-845524530905541)],
    ![60747585835970, (-37202344284958), 224169590039341, (-279853967696536), (-1883687649434956)],
    ![114189681546897, (-203337162539033), 3635771632178, (-116019034623642), (-584720383291600)],
    ![95757515650173, (-58642726555574), 1048561704029, (-156467322814043), (-1030605753940592)]]
  y0 := 141474429511111
  hy := 28084378989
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
  v0 := ![90926072483992, 58345968044349, 182485027834809, 80416210134650, 57413971163668]
  sl := ![(-366075258186787), (-320707924822129), (-483129568646446), (-356950815900848), (-330754092344359)]
  r := ![42116714663, 33235917252, 58640147503, 33844320462, 33865202433]
  C := ![![496747126778542, (-304132777682314), 5322208650303, (-104986776473621), (-534268906365110)],
    ![65152684008808, (-39889645441051), 698053717333, (-169635525735121), (-845898153762309)],
    ![60815957643063, (-37234490404291), 224312172109832, (-279829028415610), (-1885762207357481)],
    ![114324384860832, (-203380501413554), 3559081898949, (-115904389790530), (-584737219638978)],
    ![95858579854698, (-58689289951119), 1027040390182, (-156305187981843), (-1030715571072429)]]
  y0 := 141537619363836
  hy := 35105473736
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((140909758456564 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((141572724837572 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((140971516659088 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 140940637557826 30879101262 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((141048714412242 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 141010115535665 38598876577 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((141109025156892 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 141078869784567 30155372325 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((141184413587704 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 141146719372298 37694215406 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((141243310799274 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 141213862193489 29448605785 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((141316932313736 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 141280121556505 36810757231 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((141374449121908 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 141345690717822 28758404086 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((141446345132122 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 141410397127015 35948005107 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((141502513890100 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 141474429511111 28084378989 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 141537619363836 35105473736 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0230
#print axioms Run.R_T1b_0230.cover
