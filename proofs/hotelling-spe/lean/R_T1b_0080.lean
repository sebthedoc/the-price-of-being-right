import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0080

def b0 : BoxData 5 where
  v0 := ![104546280371928, 71815739107814, 201879472286182, 94412780294824, 71182940300326]
  sl := ![(-319442071428323), (-358610944010686), (-494325135157476), (-348219261928897), (-363856340813127)]
  r := ![72548186141, 54286985531, 86820547978, 58365559840, 57049845828]
  C := ![![450956133987485, (-288451230852055), 23183714752293, (-120790494823530), (-533179510749366)],
    ![57249247877090, (-36619118293132), 2943191438222, (-194043870980950), (-782550196057627)],
    ![50532970089150, (-32323093805017), 202168265559098, (-283816267320016), (-1571324062062096)],
    ![94796236029701, (-197946538283477), 15909573574056, (-134279316952579), (-571448431168719)],
    ![80952193216399, (-51780556940138), 4161763006762, (-183719917376953), (-1001920787682758)]]
  y0 := 130362399170853
  hy := 44647942755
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
  v0 := ![104455975640320, 71714456184730, 201739816229106, 94314384517438, 71080171137195]
  sl := ![(-319783232648148), (-358323937672490), (-494235345621438), (-348278817835687), (-363598954766918)]
  r := ![31952530670, 24014679712, 38137900796, 25717753825, 25147286725]
  C := ![![451261958506934, (-288561675808485), 23074162726648, (-120698636559954), (-533292855915594)],
    ![57292843977222, (-36636190483686), 2929527694683, (-193875476509650), (-782991400418940)],
    ![50591754889173, (-32351146152923), 202307527585822, (-283794226900136), (-1573254904563652)],
    ![94902966347556, (-197967174720148), 15829984322170, (-134164878471957), (-571613910134866)],
    ![81034593197425, (-51817968633730), 4143503246123, (-183535852193383), (-1002188053586708)]]
  y0 := 130441928318884
  hy := 34881205276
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
  v0 := ![104366764636340, 71614585393956, 201602022602144, 94217266918668, 70978825449393]
  sl := ![(-320119858430310), (-358040966602554), (-494146884574927), (-348337634011720), (-363345272698071)]
  r := ![68007466885, 50925068638, 81518399878, 54705729530, 53489942941]
  C := ![![451564106639639, (-288670737366850), 22965800074682, (-120607667496863), (-533403328901075)],
    ![57336077011318, (-36653151535332), 2916017598271, (-193709190052191), (-783426821897724)],
    ![50649988434192, (-32378945301312), 202445175577800, (-283772345028592), (-1575163888112267)],
    ![95008768813238, (-197987822959475), 15751332472368, (-134051676311201), (-571776254312421)],
    ![81116275886882, (-51855085088518), 4125438996212, (-183354023899861), (-1002450984278908)]]
  y0 := 130520411030755
  hy := 43601506595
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
  v0 := ![104278390521352, 71515832560229, 201465688586790, 94121144811433, 70878605034821]
  sl := ![(-320452930882064), (-357761196096442), (-494059488830088), (-348395880583284), (-363094543448166)]
  r := ![30314849617, 22788771590, 36233298446, 24393475463, 23855436040]
  C := ![![451863446085424, (-288778730087666), 22858319656032, (-120517334177279), (-533511298393197)],
    ![57379064936238, (-36670046336902), 2902622505182, (-193544531128735), (-783857731590278)],
    ![50707832322016, (-32406567847672), 202581603914373, (-283750563349537), (-1577056468144625)],
    ![95113934664109, (-198008532578669), 15673392326821, (-133939390690645), (-571935970214571)],
    ![81197465860184, (-51892006933899), 4107518866531, (-183173909364922), (-1002710374487772)]]
  y0 := 130598076214376
  hy := 34063677026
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
  v0 := ![104191089133894, 71418454750167, 201331172061444, 94026271707303, 70779771090853]
  sl := ![(-320781573824824), (-357485353262056), (-493973383324622), (-348453402870485), (-362847415857179)]
  r := ![51591845412, 38770933157, 61804461173, 41510594050, 40611883560]
  C := ![![452159175940855, (-288885366381035), 22752013009801, (-120427885866229), (-533616525682924)],
    ![57421686723372, (-36686825989501), 2889378415591, (-193381937426825), (-784282996533702)],
    ![50765126306658, (-32433936747967), 202716446632884, (-283728944475464), (-1578927554040302)],
    ![95218170254677, (-198029238728837), 15596372610777, (-133828327189557), (-572092669756461)],
    ![81277936168862, (-51928629602570), 4089791293687, (-182995989562474), (-1002965568803736)]]
  y0 := 130674719487684
  hy := 42579596282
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
  v0 := ![104104609048906, 71322165199902, 201198079812092, 93932371440140, 70682032870133]
  sl := ![(-321106746173107), (-357212624630382), (-493888311970724), (-348510367264033), (-362603158394863)]
  r := ![28779071018, 21646667605, 34455258247, 23154849663, 22650930923]
  C := ![![452452145921603, (-288990953990898), 22646578586076, (-120339072945442), (-533719362237494)],
    ![57464058985226, (-36703535116412), 2876247442772, (-193220938962350), (-784703857995457)],
    ![50822029660003, (-32461127585729), 202850090208822, (-283707430494209), (-1580782494831256)],
    ![95321763098741, (-198049991704150), 15520052234026, (-133718171706453), (-572246841544159)],
    ![81357908544048, (-51965052695148), 4072205836683, (-182819752366967), (-1003217338201903)]]
  y0 := 130750564393561
  hy := 33265309595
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
  v0 := ![104019180968419, 71227214630156, 201066761231156, 93839691649686, 70585645163242]
  sl := ![(-321427592623909), (-356943719211708), (-493804493813990), (-348566622497387), (-362362403369287)]
  r := ![48889231755, 36761695411, 58663414528, 39331573320, 38491611017]
  C := ![![452741572599829, (-289095211904134), 22542302143225, (-120251140098604), (-533819580975114)],
    ![57506062738612, (-36720125562416), 2863264872888, (-193061963524563), (-785119209259246)],
    ![50878385014140, (-32488064686747), 202982176280366, (-283686083000843), (-1582616303004796)],
    ![95424424513943, (-198070727073939), 15444635509597, (-133609223672342), (-572398110672264)],
    ![81437159913885, (-52001173355876), 4054810018711, (-182645668167099), (-1003465046165250)]]
  y0 := 130825411340149
  hy := 41581636993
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
  v0 := ![103934558782246, 71133323489765, 200936832475850, 93747962542598, 70490324480006]
  sl := ![(-321745049433541), (-356677844195506), (-493721679658645), (-348622331305829), (-362124438326173)]
  r := ![27323365130, 20563356692, 32766148843, 21981077736, 21509016073]
  C := ![![453028288002027, (-289198441166932), 22438887664274, (-120163841561236), (-533917516906489)],
    ![57547813207435, (-36736641646717), 2850393562798, (-192904551425154), (-785530262489966)],
    ![50934349296567, (-32514822602763), 203113083550727, (-283664844570764), (-1584434222865980)],
    ![95526438227131, (-198091495736572), 15369905875514, (-133501174627679), (-572546948525263)],
    ![81515909110225, (-52037090109651), 4037554333400, (-182473235653211), (-1003709440693336)]]
  y0 := 130899478631042
  hy := 32485653900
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
  v0 := ![103850968158012, 71040736317514, 200808634656276, 93657426021255, 70396319368040]
  sl := ![(-322058281680199), (-356415690969936), (-493640082826009), (-348677345767813), (-361889879492477)]
  r := ![46333278538, 34860043016, 55686207521, 37271211702, 36485920850]
  C := ![![453311525834130, (-289300367202610), 22336615212771, (-120077417481167), (-534012954036489)],
    ![57589193446369, (-36753035961924), 2837668096037, (-192749120766800), (-785935936603646)],
    ![50989767993022, (-32541327019677), 203242461121356, (-283643775779756), (-1586231368254144)],
    ![95627520494271, (-198112233724199), 15296063314503, (-133394317947992), (-572692992883524)],
    ![81593936917670, (-52072701809982), 4020485402994, (-182302914841823), (-1003949903562000)]]
  y0 := 130972571352317
  hy := 40607067375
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
  v0 := ![103768168202706, 70949180582136, 200681793073496, 93567818520219, 70303353402555]
  sl := ![(-322368203485240), (-356156486823163), (-493559460810877), (-348731825041239), (-361658032954563)]
  r := ![25943443885, 19535743100, 31161465406, 20868663688, 20426355901]
  C := ![![453592100728484, (-289401284478522), 22235194245271, (-119991625957103), (-534106211651057)],
    ![57630317251688, (-36769352488188), 2825052059879, (-192595221958865), (-786337415369234)],
    ![51044795672296, (-32567651442300), 203370680053724, (-283622819730382), (-1588012880413688)],
    ![95727951200816, (-198132992434306), 15222895714205, (-133288350774905), (-572836698568110)],
    ![81671459221348, (-52108105864131), 4003554641196, (-182134215049737), (-1004187160545640)]]
  y0 := 131044902691078
  hy := 31724271386
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((130317751228098 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((131076626962464 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((130407047113608 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 130362399170853 44647942755 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((130476809524160 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 130441928318884 34881205276 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((130564012537350 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 130520411030755 43601506595 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((130632139891402 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 130598076214376 34063677026 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((130717299083966 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 130674719487684 42579596282 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((130783829703156 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 130750564393561 33265309595 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((130866992977142 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 130825411340149 41581636993 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((130931964284942 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 130899478631042 32485653900 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((131013178419692 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 130972571352317 40607067375 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 131044902691078 31724271386 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0080
#print axioms Run.R_T1b_0080.cover
