import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0190

def b0 : BoxData 5 where
  v0 := ![95015799422568, 62051660969490, 187995432070431, 84460812308515, 61225216427804]
  sl := ![(-353131202684267), (-331094934983206), (-486057486662269), (-354401086245006), (-339630798768716)]
  r := ![28981786068, 22497173282, 38357882068, 23260049996, 23119352078]
  C := ![![483155061659032, (-299689678878725), 10931463304807, (-110061700536861), (-537146412868878)],
    ![62571535584926, (-38811646393614), 1415691357601, (-176731976599558), (-827284954350761)],
    ![57485588289347, (-35656953350407), 217371763499496, (-281087406191962), (-1785536051712322)],
    ![107833816812909, (-201347317935576), 7344333064018, (-121581090232850), (-583034059372009)],
    ![90956801110236, (-56418356506424), 2057912692139, (-164433093410838), (-1024358992897509)]]
  y0 := 138336802892755
  hy := 31013001641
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
  v0 := ![94928220584817, 61969609175263, 187874943832157, 84372947374043, 61141044606750]
  sl := ![(-353418348636950), (-330864792105567), (-485991449486334), (-354456608305386), (-339432430395432)]
  r := ![62729302612, 48532652466, 83513122150, 50338694505, 50053214197]
  C := ![![483448251403565, (-299787689635716), 10813210114995, (-109955307845706), (-537111986291361)],
    ![62625509205422, (-38834263362102), 1400734799704, (-176577757430265), (-827684809935485)],
    ![57555183404391, (-35690139346391), 217517258683784, (-281060343422248), (-1787621209665987)],
    ![107967950549871, (-201387959867678), 7263975139625, (-121460368642890), (-583089581467612)],
    ![91058732950258, (-56465789447082), 2036696191035, (-164257888507784), (-1024514535490769)]]
  y0 := 138406582146447
  hy := 38766252051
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
  v0 := ![94841483973376, 61888468231850, 187755726783374, 84285984148042, 61057797959373]
  sl := ![(-353702312565808), (-330637214986410), (-485926200974239), (-354511562879642), (-339236348146630)]
  r := ![27504315552, 21366898930, 36472774315, 22075036183, 21947490141]
  C := ![![483738540986967, (-299884641596025), 10696007478762, (-109849829085145), (-537076689644900)],
    ![62679028312864, (-38856688786550), 1385904365255, (-176425116484207), (-828080723808604)],
    ![57624190615537, (-35723036900768), 217661479764344, (-281033535071270), (-1789688782892684)],
    ![108101015620898, (-201428346808477), 7184359600518, (-121340763004897), (-583143723430815)],
    ![91159827757877, (-56512826576419), 2015647125142, (-164084415286797), (-1024667726687768)]]
  y0 := 138475634532912
  hy := 30286134414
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
  v0 := ![94755820361862, 61808449645406, 187638094060489, 84200151957055, 60975693794909]
  sl := ![(-353982352245274), (-330412796184144), (-485861909037266), (-354565804485039), (-339043059849320)]
  r := ![58803792182, 45542042568, 78435880665, 47192494260, 46940755172]
  C := ![![484025159964850, (-299980280136190), 10580170482008, (-109745549214375), (-537040658227079)],
    ![62731947803195, (-38878861745240), 1371240086929, (-176274456899072), (-828471648476756)],
    ![57692423158403, (-35755557132712), 217804039519390, (-281007053377256), (-1791733199654230)],
    ![108232649898032, (-201468366087560), 7105699277867, (-121222593627702), (-583196370709296)],
    ![91259811009738, (-56559340167079), 1994822663163, (-163913133960968), (-1024818188298317)]]
  y0 := 138543778335343
  hy := 37857668017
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
  v0 := ![94670982361203, 61729318051471, 187521701989396, 84115200923074, 60894490922644]
  sl := ![(-354259289469984), (-330190874968470), (-485798382453175), (-354619490497529), (-338851993760435)]
  r := ![26104481443, 20295024225, 34682161422, 20952319102, 20836832928]
  C := ![![484308937975302, (-300074884742228), 10465367771220, (-109642171284417), (-537003828494417)],
    ![62784417874774, (-38900845060062), 1356700180072, (-176125340649205), (-828858718547038)],
    ![57760075004798, (-35787792647864), 217945346187150, (-280980822723314), (-1793760294257809)],
    ![108363225632812, (-201508128197627), 7027767992946, (-121105521261344), (-583247704201204)],
    ![91358966047643, (-56605462045620), 1974163811397, (-163743548565011), (-1024966383614304)]]
  y0 := 138611212306498
  hy := 29576303138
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
  v0 := ![94587195628537, 61651279765969, 187406856302099, 84031355055797, 60814401359998]
  sl := ![(-354532400414629), (-329972029338908), (-485735784795532), (-354672478847916), (-338663644917569)]
  r := ![44426835012, 34526520721, 59173579416, 35658700120, 35475859636]
  C := ![![484589122107701, (-300168207018032), 10351907789709, (-109539974338958), (-536966337918100)],
    ![62836296424164, (-38922579093930), 1342323871408, (-175978161487967), (-829240909871668)],
    ![57826963225397, (-35819656440425), 218085020503981, (-280954913687014), (-1795764606287087)],
    ![108492387833730, (-201547522448463), 6950773995547, (-120989859239882), (-583297615491959)],
    ![91457023894159, (-56651067118699), 1953726641563, (-163576108872013), (-1025111946515606)]]
  y0 := 138677758988558
  hy := 36970378922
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
  v0 := ![94504218131569, 61574105295593, 187293221482368, 83948370249502, 60735189876660]
  sl := ![(-354802486571578), (-329755615137348), (-485673929972833), (-354724923329705), (-338477456385749)]
  r := ![24778096733, 19278469167, 32981260996, 19888534821, 19784108797]
  C := ![![484866523618090, (-300260519740326), 10239465797371, (-109438667127024), (-536928116873650)],
    ![62887730846933, (-38944125505895), 1328070175430, (-175832491435976), (-829619331661882)],
    ![57893278132603, (-35851239330473), 218223462576579, (-280929252186361), (-1797751857809701)],
    ![108620502113920, (-201586657837022), 6874495820875, (-120875275326683), (-583346276272118)],
    ![91554262705434, (-56696284782137), 1933453220446, (-163410329918420), (-1025255324949788)]]
  y0 := 138743612476012
  hy := 28883108532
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
  v0 := ![94422270516963, 61497995898673, 187181096034490, 83866465318950, 60657063331721]
  sl := ![(-355068842049333), (-329542196179346), (-485612977343189), (-354776685211217), (-338293910757354)]
  r := ![42091292526, 32736237975, 56164503452, 33785398553, 33620684255]
  C := ![![485140406749551, (-300351580587129), 10128343713980, (-109338522876763), (-536889304710223)],
    ![62938581990964, (-38965425921856), 1313977525694, (-175688715076768), (-829992982608398)],
    ![57958840569348, (-35882456154570), 218360300958763, (-280903907171161), (-1799716697908912)],
    ![108747220515727, (-201625425640017), 6799137225673, (-120762076016757), (-583393583962239)],
    ![91650418964444, (-56740992534258), 1913398537594, (-163246651263740), (-1025396164440351)]]
  y0 := 138808599470209
  hy := 36103885665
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
  v0 := ![94341116004655, 61422727798419, 187070152403779, 83785401799254, 60579792300559]
  sl := ![(-355332248539447), (-329331144435202), (-485552745792642), (-354827914776855), (-338112465488055)]
  r := ![23521204336, 18314318256, 31365532008, 18880504776, 18786223710]
  C := ![![485411564742597, (-300441655778885), 10018223314280, (-109239255967225), (-536849826199755)],
    ![62988994474853, (-38986540845822), 1300005724680, (-175546414258487), (-830362947096421)],
    ![58023837228763, (-35913395967190), 218495927760615, (-280878806079183), (-1801664738110003)],
    ![108872902067838, (-201663933336762), 6724481375148, (-120649935973852), (-583439701485043)],
    ![91745765688204, (-56785317359883), 1893505708484, (-163084598722986), (-1025534898145655)]]
  y0 := 138872909516549
  hy := 28206160675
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
  v0 := ![94260970335021, 61348497324571, 186960682039189, 83705393429415, 60503578613842]
  sl := ![(-355592017629579), (-329123009900907), (-485493390582160), (-354878476557760), (-337933591058871)]
  r := ![39883120250, 31041982778, 53312624657, 32014246706, 31866044173]
  C := ![![485679278620975, (-300530508918110), 9909400112613, (-109141133910665), (-536809822291743)],
    ![63038832048511, (-39007413145017), 1286192425533, (-175405964604744), (-830728246159125)],
    ![58088092663320, (-35943975414717), 218629979214275, (-280854016265168), (-1803590735186538)],
    ![108997205743120, (-201702074156229), 6650727620145, (-120539154987962), (-583484531807959)],
    ![91840044734294, (-56829139306557), 1873828655438, (-162924601864207), (-1025671182822682)]]
  y0 := 138936373378067
  hy := 35257700843
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((138305789891114 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((138971631078910 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((138367815894396 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 138336802892755 31013001641 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((138445348398498 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 138406582146447 38766252051 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((138505920667326 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 138475634532912 30286134414 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((138581636003360 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 138543778335343 37857668017 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((138640788609636 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 138611212306498 29576303138 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((138714729367480 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 138677758988558 36970378922 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((138772495584544 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 138743612476012 28883108532 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((138844703355874 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 138808599470209 36103885665 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((138901115677224 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 138872909516549 28206160675 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 138936373378067 35257700843 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0190
#print axioms Run.R_T1b_0190.cover
