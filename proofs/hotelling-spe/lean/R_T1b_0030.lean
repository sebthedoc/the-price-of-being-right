import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0030

def b0 : BoxData 5 where
  v0 := ![108611661438595, 76582927880977, 208357580326108, 98938871945620, 76009922654408]
  sl := ![(-303657131048414), (-372156199296694), (-498633813660237), (-345513136207459), (-376094645853955)]
  r := ![2718558322, 2026556695, 3098464487, 2198598465, 2131294127]
  C := ![![437240836208682, (-283447327180502), 27963917347951, (-124667953477482), (-526456553379457)],
    ![55482354660521, (-35967192064146), 3548396790770, (-201687962645073), (-762166051267054)],
    ![48071793665653, (-31163194969279), 195968494034635, (-284673533959728), (-1485864452402812)],
    ![90405357208551, (-197319560588772), 19466854523996, (-139249187625227), (-562759104331493)],
    ![77566585092199, (-50283595223044), 4960802822740, (-192002854723919), (-988688664981497)]]
  y0 := 126689494639315
  hy := 12325951041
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
  v0 := ![108581736592641, 76546264924127, 208308452198654, 98904827960372, 75972871181562]
  sl := ![(-303776389900331), (-372051779606987), (-498600109066147), (-345533289578287), (-375999678317691)]
  r := ![4237852431, 3150603945, 4820182610, 3424117927, 3314942260]
  C := ![![437341247054191, (-283484266953725), 27929860159030, (-124641418807408), (-526517896670652)],
    ![55493799460289, (-35971039014593), 3543992406522, (-201631313403898), (-762320244758731)],
    ![48088470747544, (-31170910520370), 196013678663769, (-284668339938570), (-1486484044994376)],
    ![90434502044109, (-197321823762053), 19440835300036, (-139214087086104), (-562832271730564)],
    ![77588984677681, (-50293121431354), 4955053991649, (-191941997200274), (-988794953714316)]]
  y0 := 126717228029157
  hy := 15407438801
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
  v0 := ![108544314011091, 76500450693410, 208247046707903, 98862270186166, 75926569995728]
  sl := ![(-303925464584096), (-371921300929092), (-498558002891494), (-345558486070907), (-375881023038926)]
  r := ![6613485692, 4908438878, 7513671685, 5340264762, 5165822311]
  C := ![![437466831100489, (-283530462437667), 27887245397171, (-124608190429118), (-526594356526258)],
    ![55508147869217, (-35975872261736), 3538483905802, (-201560476967741), (-762512976477690)],
    ![48109358817951, (-31180578237028), 196070192935760, (-284661818005429), (-1487259055589766)],
    ![90471020167209, (-197324707237680), 19408293861446, (-139170157123642), (-562923571891614)],
    ![77617053600248, (-50305068946524), 4947862710666, (-191865887376594), (-988927681142380)]]
  y0 := 126751894766459
  hy := 19259298501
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
  v0 := ![108507263173725, 76455129510856, 208186285961129, 98820152666882, 75880765496447]
  sl := ![(-304072987563933), (-371792231648981), (-498516362213202), (-345583425370856), (-375763662996940)]
  r := ![4046885621, 3010138662, 4607471520, 3269847681, 3166529287]
  C := ![![437591183994861, (-283576199356544), 27845027192079, (-124575242544428), (-526669779886054)],
    ![55522393150112, (-35980681980269), 3533029465814, (-201490351251010), (-762703689592564)],
    ![48130074910125, (-31190170682048), 196126155181081, (-284655331901996), (-1488026562610400)],
    ![90507253103445, (-197327620252030), 19376072336584, (-139126625453825), (-563013746920676)],
    ![77644906043382, (-50316935442275), 4940740579750, (-191790528942552), (-989058879898481)]]
  y0 := 126786200391913
  hy := 15046326953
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
  v0 := ![108470682220806, 76410420078294, 208126329671642, 98778586345346, 75835577707002]
  sl := ![(-304218570511304), (-371664909649972), (-498475295680727), (-345608041706979), (-375647904966411)]
  r := ![6314675185, 4688465495, 7180437471, 5098840270, 4933456521]
  C := ![![437713975683351, (-283621356470057), 27803318304149, (-124542664215083), (-526743976523498)],
    ![55536496124297, (-35985454519190), 3527643541265, (-201421121815229), (-762891882734452)],
    ![48150562870942, (-31199661685312), 196181416874369, (-284648899891095), (-1488784527054930)],
    ![90543102102524, (-197330552986353), 19344256173433, (-139083608800737), (-563102565582389)],
    ![77672465979360, (-50328688105168), 4933706518557, (-191716121729672), (-989188209793971)]]
  y0 := 126820054627557
  hy := 18807908691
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
  v0 := ![108424931406261, 76354554817510, 208051391253035, 98726624279410, 75779112543367]
  sl := ![(-304400550570754), (-371505825604528), (-498423999200866), (-345638819436629), (-375503288207882)]
  r := ![9861313170, 7313683912, 11206842752, 7959017730, 7696960733]
  C := ![![437867569951688, (-283677833468093), 27751117658176, (-124501852001083), (-526836394674898)],
    ![55554187804822, (-35991456591065), 3520906566216, (-201334548197009), (-763127109548942)],
    ![48176234873884, (-31211560004732), 196250544049604, (-284640816312699), (-1489732760882912)],
    ![90588042945892, (-197334299921097), 19304459950763, (-139029757394809), (-563213351515014)],
    ![77707019156489, (-50343437953189), 4924906020594, (-191623056451015), (-989349672883226)]]
  y0 := 126862372422111
  hy := 23509885863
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
  v0 := ![108367704413709, 76284756865676, 207957729069842, 98661665188958, 75708561652604]
  sl := ![(-304628027601548), (-371307077508849), (-498359935971488), (-345677303140295), (-375322643543100)]
  r := ![20038053517, 14905885181, 22977112003, 16190216502, 15711095297]
  C := ![![438059726067089, (-283748477316327), 27685765980952, (-124450697306574), (-526951404817137)],
    ![55576400633921, (-35999015924559), 3512478163260, (-201226273804927), (-763421120565051)],
    ![48208421760054, (-31226486833313), 196337031340849, (-284630643935716), (-1490919271588977)],
    ![90644421385630, (-197339110043010), 19254673967640, (-138962317415554), (-563351462783912)],
    ![77750371825495, (-50361967337951), 4913892949298, (-191506637099217), (-989551190130055)]]
  y0 := 126915269665302
  hy := 29387357328
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1b.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1b.progs 12) b6 = true := by decide +kernel
theorem b6_iii_4_0 : iiiRec (Cert.T1b.progs 12) b6 10 0 4 = true := by decide +kernel
theorem b6_iii_4_1 : iiiRec (Cert.T1b.progs 12) b6 10 1 4 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1b.progs 12) b6 11 0 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_0 b6_iii_4_1
theorem b6_iii_4_2 : iiiRec (Cert.T1b.progs 12) b6 10 2 4 = true := by decide +kernel
theorem b6_iii_4_3 : iiiRec (Cert.T1b.progs 12) b6 10 3 4 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1b.progs 12) b6 11 1 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_2 b6_iii_4_3
theorem b6_iii_1_0 : iiiRec (Cert.T1b.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1b.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 5 where
  v0 := ![108311031451648, 76215722733833, 207865054380395, 98597375634926, 75638779073787]
  sl := ![(-304853136977649), (-371110516703735), (-498296602880419), (-345715398745666), (-375144018804087)]
  r := ![9420460122, 6989763210, 10718832320, 7602501630, 7354302310]
  C := ![![438250058843276, (-283818437080068), 27620984678170, (-124399923101903), (-527064655556723)],
    ![55598489333868, (-36006558421010), 3504129642500, (-201119064729182), (-763712044768363)],
    ![48240379244964, (-31241317063580), 196422703525042, (-284620503454705), (-1492094758503236)],
    ![90700433788878, (-197344008206337), 19205362002111, (-138895442669416), (-563487729157032)],
    ![77793449046443, (-50380404241601), 4902980891424, (-191391334659211), (-989750267091534)]]
  y0 := 126967615895542
  hy := 22958872912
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
  v0 := ![108255063145088, 76147632771648, 207773610635793, 98533925049452, 75569947240655]
  sl := ![(-305075285985636), (-370916656325251), (-498234164437921), (-345753005703320), (-374967879258024)]
  r := ![19028516356, 14160009090, 21841815770, 15372709896, 14920966402]
  C := ![![438438060786905, (-283887526538242), 27556948083276, (-124349668523949), (-527175867909021)],
    ![55620391793580, (-36014061879180), 3495883195624, (-201013205524052), (-763999117855141)],
    ![48272019395570, (-31256009486537), 196507332257574, (-284610424386128), (-1493256084169590)],
    ![90755924805430, (-197348976467730), 19156655331513, (-138829314247609), (-563621806100200)],
    ![77836131054719, (-50398696410553), 4892198954234, (-191277456143649), (-989946391615156)]]
  y0 := 127019273359594
  hy := 28698591140
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1b.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1b.progs 12) b8 = true := by decide +kernel
theorem b8_iii_4_0 : iiiRec (Cert.T1b.progs 12) b8 10 0 4 = true := by decide +kernel
theorem b8_iii_4_1 : iiiRec (Cert.T1b.progs 12) b8 10 1 4 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1b.progs 12) b8 11 0 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_0 b8_iii_4_1
theorem b8_iii_4_2 : iiiRec (Cert.T1b.progs 12) b8 10 2 4 = true := by decide +kernel
theorem b8_iii_4_3 : iiiRec (Cert.T1b.progs 12) b8 10 3 4 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1b.progs 12) b8 11 1 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_2 b8_iii_4_3
theorem b8_iii_1_0 : iiiRec (Cert.T1b.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1b.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 5 where
  v0 := ![108185045429273, 76062570333509, 207659322060029, 98454602110066, 75483952887309]
  sl := ![(-305352974093401), (-370674490244341), (-498156202134777), (-345800032243359), (-374747893348078)]
  r := ![31800402797, 23656555603, 36564428473, 25687095900, 24940216236]
  C := ![![438673305164415, (-283973958079281), 27476751860191, (-124286643130552), (-527314116317046)],
    ![55647915415158, (-36023525054438), 3485564189565, (-200880796943818), (-764357927502409)],
    ![48311713546074, (-31274454943478), 196613235464370, (-284597725274358), (-1494709569871442)],
    ![90825589575587, (-197355374485382), 19095711063393, (-138746467467800), (-563788848037915)],
    ![77889722993017, (-50421698041862), 4878702592436, (-191134978090812), (-990191081615697)]]
  y0 := 127083845189659
  hy := 35873238925
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_4_0 : iiiRec (Cert.T1b.progs 12) b9 10 0 4 = true := by decide +kernel
theorem b9_iii_4_1 : iiiRec (Cert.T1b.progs 12) b9 10 1 4 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_0 b9_iii_4_1
theorem b9_iii_4_2 : iiiRec (Cert.T1b.progs 12) b9 10 2 4 = true := by decide +kernel
theorem b9_iii_4_3 : iiiRec (Cert.T1b.progs 12) b9 10 3 4 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_2 b9_iii_4_3
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((126677168688274 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((127119718428584 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((126701820590356 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 126689494639315 12325951041 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((126732635467958 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 126717228029157 15407438801 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((126771154064960 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 126751894766459 19259298501 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((126801246718866 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 126786200391913 15046326953 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((126838862536248 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 126820054627557 18807908691 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((126885882307974 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 126862372422111 23509885863 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((126944657022630 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 126915269665302 29387357328 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((126990574768454 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 126967615895542 22958872912 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((127047971950734 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 127019273359594 28698591140 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 127083845189659 35873238925 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0030
#print axioms Run.R_T1b_0030.cover
