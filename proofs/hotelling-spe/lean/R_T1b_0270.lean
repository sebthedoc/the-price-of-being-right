import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0270

def b0 : BoxData 5 where
  v0 := ![88422534495920, 56195330361554, 179219996766318, 77994642007956, 55192134009700]
  sl := ![(-373512946670837), (-314678511562955), (-481477385416628), (-358455866237404), (-325672770040101)]
  r := ![32123600552, 25645333771, 46128342710, 25849231581, 25957919072]
  C := ![![504948941968110, (-306705493580940), 1811973161954, (-101790868888988), (-531277560476727)],
    ![66780178433632, (-40562215078775), 239635893880, (-165400608105962), (-857308664731400)],
    ![62923999799473, (-38219975947198), 228727310856947, (-279083071223077), (-1950319441761093)],
    ![118507003717558, (-204743448658697), 1209595660397, (-112404035702575), (-584924993480394)],
    ![98981656884333, (-60121361601122), 355188596101, (-151388283800896), (-1033721840074673)]]
  y0 := 143443130232574
  hy := 30745779006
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
  v0 := ![88349840510963, 56134120816161, 179126321384904, 77924893924839, 55128782637995]
  sl := ![(-373723188347218), (-314506796142883), (-481430809159432), (-358498779008089), (-325528807930281)]
  r := ![18056574273, 14429289033, 25905626905, 14529441020, 14587180625]
  C := ![![505185548889310, (-306778396479449), 1709312770255, (-101697257151539), (-531177336975916)],
    ![66827830690324, (-40581791748500), 226114275554, (-165278908491586), (-857641061884389)],
    ![62985871809420, (-38248728208945), 228857639238666, (-279061900784070), (-1952234330751720)],
    ![118630624253374, (-204784173330239), 1141019728366, (-112302259522008), (-584921217801831)],
    ![99073508204669, (-60163264858713), 335218640241, (-151246221725965), (-1033799406057202)]]
  y0 := 143497896151428
  hy := 24020139848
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
  v0 := ![88278062943222, 56073749405214, 179033887453863, 77856055396566, 55066292286306]
  sl := ![(-373930457982765), (-314337423590288), (-481384893327777), (-358541103474434), (-325386850140898)]
  r := ![30443846447, 24322748516, 43790921640, 24499896591, 24607538560]
  C := ![![505419083428354, (-306850278052742), 1607908781575, (-101604784579230), (-531077649812923)],
    ![66874901352522, (-40601122410290), 212751644481, (-165158813762273), (-857969348037323)],
    ![63046997985281, (-38277123869060), 228986448094692, (-279041028901853), (-1954127409813366)],
    ![118752802588510, (-204824444371576), 1073288982745, (-112201761686410), (-584916988675576)],
    ![99164261791492, (-60204654516033), 315475003974, (-151105990504207), (-1033875461958544)]]
  y0 := 143551941466086
  hy := 30025174810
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
  v0 := ![88188285050883, 55998330860888, 178918357430406, 77769995811932, 54988217659622]
  sl := ![(-374189256092008), (-314125824132060), (-481327564726060), (-358593975384772), (-325209556199996)]
  r := ![69008013108, 54930311238, 100007149507, 55544083302, 55817601487]
  C := ![![505711057784663, (-306940042671336), 1481022290152, (-101489065021374), (-530951947751422)],
    ![66933802797932, (-40625301683042), 196021922761, (-165008700677595), (-858380075019527)],
    ![63123500815016, (-38312648567743), 229147732935369, (-279014967643209), (-1956498504982374)],
    ![118905782794291, (-204874897684411), 988545800419, (-112076054859338), (-584910999375883)],
    ![99277858144713, (-60256443963763), 290744524106, (-150930648161615), (-1033969847404297)]]
  y0 := 143619498109408
  hy := 37531468512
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
  v0 := ![88099381235946, 55923747906375, 178804044381258, 77684820193598, 54910998180018]
  sl := ![(-374445040495675), (-313916555564494), (-481270905367561), (-358646258989603), (-325034276182042)]
  r := ![28875542711, 23091144312, 41625091727, 23240647236, 23348395642]
  C := ![![506000051134721, (-307028775962266), 1355314106460, (-101374410496246), (-530826359262594)],
    ![66992159357051, (-40649246260626), 179437568030, (-164860157487646), (-858786930334613)],
    ![63199310467603, (-38347835916248), 229307638257611, (-278989209903115), (-1958850112025258)],
    ![119057450542574, (-204924950290817), 904598192871, (-111951565509780), (-584904303575204)],
    ![99390439513183, (-60307750794988), 266215911278, (-150757074342021), (-1034062500255284)]]
  y0 := 143686351037695
  hy := 29321459775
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
  v0 := ![88011587687331, 55850195018573, 178691248635628, 77600753137642, 54834835539656]
  sl := ![(-374697147377345), (-313710163697399), (-481215061471079), (-358697817271099), (-324861464861000)]
  r := ![64541651573, 51435707685, 93731348160, 51957667887, 52229432817]
  C := ![![506285299737379, (-307116247051907), 1231120539296, (-101261128254358), (-530701256898943)],
    ![67049814654081, (-40672892246267), 163043256479, (-164713575280440), (-859188831869323)],
    ![63274223465242, (-38382591901935), 229465733770362, (-278963823134647), (-1961175878497238)],
    ![119207396433281, (-204974465645405), 821670221324, (-111828625001000), (-584896945986210)],
    ![99501703125936, (-60358437535441), 241955653219, (-150585728235599), (-1034153202345442)]]
  y0 := 143752324322188
  hy := 36651824718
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
  v0 := ![87924650520736, 55777455914465, 178579640722878, 77517549888230, 54759506115268]
  sl := ![(-374946321234312), (-313506041782800), (-481159867350890), (-358748801197604), (-324690611880309)]
  r := ![27390588923, 21923646430, 39568408326, 22048187706, 22155634196]
  C := ![![506567632455926, (-307202713678330), 1108084718513, (-101148893272029), (-530576316943765)],
    ![67106934123728, (-40696307755581), 146792182217, (-164568526686334), (-859586940517653)],
    ![63348454426337, (-38417016525019), 229622471255763, (-278938732934255), (-1963482426579866)],
    ![119356047772492, (-205023583463940), 739523089008, (-111706878410962), (-584888931662674)],
    ![99611967163931, (-60408649639215), 217894890086, (-150416112430233), (-1034242243362636)]]
  y0 := 143817610384966
  hy := 28634238060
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
  v0 := ![87838800640424, 55705720304667, 178469513878009, 77435429829688, 54685206699231]
  sl := ![(-375191915382983), (-313304722351037), (-481105465532080), (-358799077206839), (-324522160713700)]
  r := ![60401096033, 48192828820, 87900605347, 48632732926, 48902077506]
  C := ![![506846303325107, (-307287950880555), 986535631073, (-101038006126685), (-530451908329655)],
    ![67163364811768, (-40719430351676), 130728096575, (-164425393551483), (-859980197471177)],
    ![63421804240577, (-38451017869482), 229777429106522, (-278914004944710), (-1965763528357403)],
    ![119503003605223, (-205072169922574), 658375969478, (-111586649664556), (-584880307545844)],
    ![99720935305432, (-60458252667265), 194098793258, (-150248675554712), (-1034329413530376)]]
  y0 := 143882037420601
  hy := 35792797575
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
  v0 := ![87753789724382, 55634777290539, 178360546438651, 77354153864077, 54611719174971]
  sl := ![(-375434655062098), (-313105613706122), (-481051694692799), (-358848792560015), (-324355614062558)]
  r := ![25984438602, 20816852102, 37615329087, 20918882555, 21025675218]
  C := ![![507122122262370, (-307372209827546), 866123837786, (-100928148482717), (-530327707489125)],
    ![67219268742264, (-40742326688741), 114805109973, (-164283758522790), (-860369738698901)],
    ![63494483174508, (-38484693821165), 229931050295803, (-278889566633656), (-1968025681612138)],
    ![119648683011691, (-205120362282386), 577995113767, (-111467591534871), (-584871073780119)],
    ![99828919378002, (-60507389062466), 170499773088, (-150082931457614), (-1034414991141359)]]
  y0 := 143945793341281
  hy := 27963123105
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
  v0 := ![87669843503903, 55564811937903, 178253024714498, 77273936283601, 54539235558088]
  sl := ![(-375673910258400), (-312909235435261), (-480998693765664), (-358897817063486), (-324191404398975)]
  r := ![56558104223, 45178515766, 82474795850, 45546061261, 45811742538]
  C := ![![507394360673929, (-307455271313376), 747171146212, (-100819614372861), (-530204079580594)],
    ![67274496315546, (-40764935758636), 99066064621, (-164143994422458), (-860754528226403)],
    ![63566296403321, (-38517954517885), 230082921753602, (-278865481881534), (-1970262781028542)],
    ![119792693339390, (-205168029401837), 498594904681, (-111350020664703), (-584861279330237)],
    ![99935629391299, (-60555927361046), 147161704085, (-149919318442506), (-1034498774464695)]]
  y0 := 144008710368267
  hy := 34953903881
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((143412384453568 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((144043664272148 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((143473876011580 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 143443130232574 30745779006 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((143521916291276 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 143497896151428 24020139848 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((143581966640896 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 143551941466086 30025174810 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((143657029577920 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 143619498109408 37531468512 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((143715672497470 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 143686351037695 29321459775 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((143788976146906 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 143752324322188 36651824718 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((143846244623026 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 143817610384966 28634238060 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((143917830218176 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 143882037420601 35792797575 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((143973756464386 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 143945793341281 27963123105 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 144008710368267 34953903881 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0270
#print axioms Run.R_T1b_0270.cover
