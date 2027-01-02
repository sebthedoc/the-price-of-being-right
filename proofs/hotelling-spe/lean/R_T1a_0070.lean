import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0070

def b0 : BoxData 4 where
  v0 := ![82915128043732, 51691702949228, 72775028463497, 50535680560797]
  sl := ![(-381099626401468), (-304649735517701), (-357620856494183), (-313728478892093)]
  r := ![22898361803, 24341130548, 23342433728, 23640546318]
  C := ![![(-57781013454274), (-226613219399650), (-96845473819124), (-545040780063574)],
    ![(-7780833111873), (-30515900218474), (-155501123942534), (-875151419597524)],
    ![(-38503707125994), (-371223683427413), (-105863935560098), (-595796166231176)],
    ![(-11721227656673), (-45969860613415), (-141162112361258), (-1043249635146482)]]
  y0 := 147541369315533
  hy := 31418196766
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
  v0 := ![82819406086640, 51615211201876, 72685217988040, 50456915333993]
  sl := ![(-381185722761083), (-304495168239288), (-357588228853825), (-313521374945505)]
  r := ![38692837698, 41113239348, 39433354321, 39951671620]
  C := ![![(-57691764791383), (-226500500771525), (-96768572134808), (-545392416059054)],
    ![(-7771015197365), (-30509360219281), (-155325048473493), (-875419587089026)],
    ![(-38443543178827), (-371174320559892), (-105755350445309), (-596042339140728)],
    ![(-11709873441073), (-45973497395426), (-140987894524058), (-1043433194875910)]]
  y0 := 147612060258256
  hy := 39272745957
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
  v0 := ![82724659961172, 51539554438174, 72596351089295, 50379021753050]
  sl := ![(-381270811084147), (-304342368922063), (-357556067281856), (-313316656194480)]
  r := ![21743777258, 23115860495, 22162152945, 22444073666]
  C := ![![(-57603494214212), (-226388969476173), (-96692353201148), (-545740372172878)],
    ![(-7761291069301), (-30502849019012), (-155150759564519), (-875684896110684)],
    ![(-38384054516411), (-371125541416715), (-105647827192637), (-596285876003282)],
    ![(-11698623963241), (-45977061972639), (-140815488892068), (-1043614761495688)]]
  y0 := 147682014836991
  hy := 30681832778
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
  v0 := ![82631139777281, 51464930368071, 72508661312727, 50302202939018]
  sl := ![(-381354671276772), (-304191733613539), (-357524451663895), (-313114852785093)]
  r := ![36689878170, 38990956497, 37386791296, 37877608973]
  C := ![![(-57516432249872), (-226278918490048), (-96617021850064), (-546083733501288)],
    ![(-7751686631967), (-30496385101479), (-154978717622968), (-875946651141124)],
    ![(-38325395846550), (-371077471672336), (-105541651323912), (-596526138885695)],
    ![(-11687509301352), (-45980546099644), (-140645349313598), (-1043793860531171)]]
  y0 := 147751048960741
  hy := 38352290972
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
  v0 := ![82514210646191, 51371702203176, 72399059971593, 50206248978205]
  sl := ![(-381459344728236), (-304003653174787), (-357485103209730), (-312862907376082)]
  r := ![83094053856, 88215014635, 84662162328, 85938526048]
  C := ![![(-57407670589891), (-226141372535858), (-96522696714298), (-546512912484282)],
    ![(-7739669571712), (-30488251516501), (-154763600616291), (-876273757349700)],
    ![(-38252138321971), (-371017478526345), (-105408837521815), (-596826370963757)],
    ![(-11673597524537), (-45984854279993), (-140432671517308), (-1044017625301675)]]
  y0 := 147837341615428
  hy := 47940363715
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
  v0 := ![82398467961784, 51279501892111, 72290612158023, 50111370523516]
  sl := ![(-381562761620453), (-303817764810112), (-357446351236113), (-312613923277798)]
  r := ![34823924361, 37014750445, 35479133741, 35944741873]
  C := ![![(-57300113737574), (-226005278692668), (-96429178223390), (-546937596343633)],
    ![(-7727765122545), (-30480143864829), (-154550653900903), (-876597361040182)],
    ![(-38179715664268), (-370958212753375), (-105277304626668), (-597123370777414)],
    ![(-11659810476601), (-45989066066022), (-140222205581502), (-1044238940759821)]]
  y0 := 147922735388294
  hy := 37453409151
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
  v0 := ![82284217473775, 51188569995564, 72183602787617, 50017814472661]
  sl := ![(-381664655483534), (-303634548605330), (-357408290599029), (-312368542836656)]
  r := ![77820304632, 82627124270, 79269741953, 80458291820]
  C := ![![(-57194042102806), (-225870994311051), (-96336718831227), (-547356668661082)],
    ![(-7716005084215), (-30472085490094), (-154340440483845), (-876916614639131)],
    ![(-38108315699427), (-370899826274179), (-105147402617175), (-597416361208336)],
    ![(-11646185147143), (-45993172057808), (-140014505593416), (-1044457229528157)]]
  y0 := 148007005558883
  hy := 46816761438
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
  v0 := ![82171127087851, 51098639272083, 72077719289304, 49925305236523]
  sl := ![(-381765329073613), (-303453461324993), (-357370803344886), (-312126037811276)]
  r := ![33055545125, 35141518387, 33671730106, 34113508717]
  C := ![![(-57089143737896), (-225738126960608), (-96245055072717), (-547771352860919)],
    ![(-7704355617784), (-30464054857465), (-154132349800177), (-877232453198618)],
    ![(-38037727489113), (-370842144862527), (-105018756357690), (-597706201137916)],
    ![(-11632682489048), (-45997185886359), (-139808965980305), (-1044673133162688)]]
  y0 := 148090397915194
  hy := 36575594873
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
  v0 := ![82059495515711, 51009944412461, 71973239857719, 49834083616509]
  sl := ![(-381864522893813), (-303274970924124), (-357333981380692), (-311887034187220)]
  r := ![72919361187, 77437827842, 74263016681, 75371475207]
  C := ![![(-56985692189153), (-225607025550100), (-96154434212940), (-548180558755573)],
    ![(-7692847828415), (-30456075023487), (-153926931943497), (-877544049330614)],
    ![(-37968134182502), (-370785316499641), (-104891708030924), (-597992132010073)],
    ![(-11619338712323), (-46001098609896), (-139606127843858), (-1044886088212511)]]
  y0 := 148172693003658
  hy := 45719493591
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
  v0 := ![81948998244680, 50922224800151, 71869859327224, 49743880967379]
  sl := ![(-381962531583688), (-303098548440516), (-357297710734909), (-311650822993080)]
  r := ![31379514028, 33365772798, 31959171630, 32378425905]
  C := ![![(-56883383279911), (-225477306980105), (-96064597848457), (-548585480911066)],
    ![(-7681448589827), (-30448124599369), (-153723590204952), (-877852315511605)],
    ![(-37899330257149), (-370729171726905), (-104765890630105), (-598274991845139)],
    ![(-11606115560393), (-46004923233559), (-139405399771141), (-1045096720371863)]]
  y0 := 148254130851616
  hy := 35718354367
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((147509951118767 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((148289849205983 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((147572787512299 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 147541369315533 31418196766 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((147651333004213 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 147612060258256 39272745957 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((147712696669769 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 147682014836991 30681832778 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((147789401251713 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 147751048960741 38352290972 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((147885281979143 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 147837341615428 47940363715 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((147960188797445 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 147922735388294 37453409151 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((148053822320321 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 148007005558883 46816761438 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((148126973510067 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 148090397915194 36575594873 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((148218412497249 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 148172693003658 45719493591 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 148254130851616 35718354367 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0070
#print axioms Run.R_T1a_0070.cover
