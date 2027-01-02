import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0260

def b0 : BoxData 5 where
  v0 := ![89195823883373, 56850691273954, 180220340031977, 78738526701384, 55870019036051]
  sl := ![(-371256294625197), (-316516556624586), (-481977555880770), (-357996473014967), (-327216325365356)]
  r := ![52712330646, 41817403277, 75314691061, 42403017375, 42551377898]
  C := ![![502426446946163, (-305923585693156), 2901585089050, (-102784001053553), (-532297543369155)],
    ![66274538464063, (-40354054947385), 382745004288, (-166699648461632), (-853777329904775)],
    ![62268038070010, (-37914527780614), 227348593505511, (-279310172618989), (-1930094515707327)],
    ![117199396163857, (-204314089305914), 1937852270101, (-113486330636323), (-584933333849994)],
    ![98008472833062, (-59676602654266), 566013045494, (-152901987266642), (-1032863013375316)]]
  y0 := 142858625734900
  hy := 34616669726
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
  v0 := ![89114468916509, 56781375285183, 180114762067058, 78660097357214, 55798355730879]
  sl := ![(-371495438264281), (-316322189052333), (-481924522970750), (-358045048253848), (-327052874691660)]
  r := ![23435941255, 18654649510, 33317127897, 18848658947, 18904018808]
  C := ![![502692302141623, (-306006393709786), 2787166234797, (-102679753522181), (-532194226473906)],
    ![66327621845093, (-40375944246000), 367752016996, (-166562599074080), (-854148486444185)],
    ![62336855584972, (-37946625185024), 227492992792259, (-279286123851559), (-1932209988447687)],
    ![117336320247500, (-204358923056652), 1861341141333, (-113372501786227), (-584935210262027)],
    ![98110516009950, (-59723304019788), 543971563393, (-152742521704329), (-1032956277908784)]]
  y0 := 142920286677849
  hy := 27044273223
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
  v0 := ![89034133078256, 56713013079259, 180010584668368, 78582689548794, 55727670450824]
  sl := ![(-371731188460912), (-316130487816882), (-481872250611502), (-358092959716442), (-326891718442191)]
  r := ![39870211176, 31729959741, 56843062497, 32070784253, 32180133856]
  C := ![![502954719084291, (-306088039084156), 2674130177569, (-102576756181735), (-532091278967183)],
    ![66380067163344, (-40397562288102), 352932250270, (-166427354519054), (-854515071416904)],
    ![62404856473524, (-37978329703490), 227635731686841, (-279262411078391), (-1934301775826526)],
    ![117471678989064, (-204403274196144), 1785763878776, (-113260089827955), (-584936424840064)],
    ![98211361106195, (-59769442051389), 522174173040, (-152585102992568), (-1033047700710538)]]
  y0 := 142981136292600
  hy := 33805341528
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
  v0 := ![88954583926473, 56645403765177, 179907503568703, 78506077878062, 55657755757211]
  sl := ![(-371964240138038), (-315940889617541), (-481820583872271), (-358140347474980), (-326732381058445)]
  r := ![22240394876, 17716842431, 31676942828, 17888703197, 17944885771]
  C := ![![503214460211772, (-306168761956284), 2562151883412, (-102474713350346), (-531988435444162)],
    ![66432024949741, (-40418971316030), 338243336196, (-166293520585882), (-854878145090483)],
    ![62472235684316, (-38009732566228), 227777218832815, (-279238965034792), (-1936375846307058)],
    ![117605858552241, (-204447267963691), 1710902671209, (-113148770145259), (-584937003616579)],
    ![98311296711856, (-59815149167054), 500558894760, (-152429274094053), (-1033137569590191)]]
  y0 := 143041352057196
  hy := 26410423068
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
  v0 := ![88876032622381, 56578723799981, 179805789628838, 78430464319797, 55588794396452]
  sl := ![(-372193987198970), (-315753889344501), (-481769656321400), (-358187087169709), (-326575276487537)]
  r := ![37767517692, 30081046148, 53945366606, 30382364848, 30492360607]
  C := ![![503470839161815, (-306248351881733), 2451530556469, (-102373898150507), (-531886000541388)],
    ![66483356114384, (-40440114210969), 323724764839, (-166161449700908), (-855236743203976)],
    ![62538812612994, (-38040749933512), 227917074376850, (-279215847294792), (-1938426611957914)],
    ![117738497430235, (-204490784586700), 1636957076994, (-113038838836477), (-584936966997446)],
    ![98410054456003, (-59860303003678), 479184168768, (-152275447119322), (-1033225668704922)]]
  y0 := 143100775509099
  hy := 33013028835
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
  v0 := ![88798251837858, 56512777270965, 179705145787252, 78355628691541, 55520584019887]
  sl := ![(-372421106842608), (-315568937629407), (-481719317085605), (-358233315484306), (-326419941279820)]
  r := ![21108425510, 16828591842, 30120946428, 16979928476, 17036888042]
  C := ![![503724600971299, (-306327042965319), 2341947965449, (-102274021008950), (-531783708766682)],
    ![66534208079062, (-40461051887477), 309335007548, (-166030756870181), (-855591902966711)],
    ![62604778233567, (-38071471107048), 228055698841456, (-279192990282851), (-1940459926539030)],
    ![117869974277173, (-204533947089877), 1563713920310, (-112929978334786), (-584936336336840)],
    ![98507917134484, (-59905033238983), 457989178350, (-152123175384195), (-1033312275245591)]]
  y0 := 143159579966710
  hy := 25791428776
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
  v0 := ![88721447992065, 56447736329290, 179605836510910, 78281768277095, 55453302949125]
  sl := ![(-372645008369378), (-315386517349544), (-481669696370889), (-358278911137289), (-326266779133406)]
  r := ![35779978080, 28520808171, 51199487537, 28786252782, 28896372112]
  C := ![![503975075215301, (-306404630068422), 2233696776453, (-102175349100683), (-531681861760227)],
    ![66584444799846, (-40481728522968), 295112728834, (-165901786216175), (-855942681180016)],
    ![62669955834973, (-38101814114152), 228192720190101, (-279170453979379), (-1942470314226034)],
    ![117999935110549, (-204576638101043), 1491368380960, (-112822478087119), (-584935134219598)],
    ![98604622116672, (-59949220206551), 437031189432, (-151972861519477), (-1033397181051199)]]
  y0 := 143217610681456
  hy := 32239285970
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
  v0 := ![88645398767198, 56383409911006, 179507571771434, 78208667990524, 55386753795182]
  sl := ![(-372866351715922), (-315206092704012), (-481620647243223), (-358324007500829), (-326115338373257)]
  r := ![20035911852, 15986174063, 28643004590, 16118817710, 16176272515]
  C := ![![504222989904128, (-306481341412391), 2126465443241, (-102077598861946), (-531580194231765)],
    ![66634210638387, (-40502203725958), 281017226698, (-165774161751247), (-856290092481518)],
    ![62734532478696, (-38131866360567), 228328530958129, (-279148172463702), (-1944463515794554)],
    ![118128751175725, (-204618978444181), 1419711832008, (-112716027442451), (-584933377617746)],
    ![98700446489040, (-59992990886264), 416250533779, (-151824068972213), (-1033480653113153)]]
  y0 := 143275036909589
  hy := 25186942163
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
  v0 := ![88570305941540, 56319965970296, 179410609793996, 78136520532550, 55321110565269]
  sl := ![(-373084561172247), (-315028134859758), (-481572296637433), (-358368486295697), (-325966012716839)]
  r := ![33900037143, 27042671002, 48594502377, 27276092563, 27385492742]
  C := ![![504467690188224, (-306556977025872), 2020540222943, (-101981031636118), (-531479004702442)],
    ![66683372536692, (-40522422942708), 267086354652, (-165648219489035), (-856633214298693)],
    ![62798335272753, (-38161547702469), 228462766787539, (-279126204163365), (-1946434165678716)],
    ![118256075883546, (-204660853111838), 1348935163004, (-112610909336754), (-584931091120468)],
    ![98795133254587, (-60036228254963), 395703321450, (-151677191105854), (-1033562490653978)]]
  y0 := 143331707529455
  hy := 31483677703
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
  v0 := ![88495952105548, 56257218166086, 179314667415048, 78065115797323, 55256180703338]
  sl := ![(-373300279862821), (-314852121229083), (-481524501444570), (-358412477658314), (-325818361939991)]
  r := ![19019640120, 15187169625, 27239152372, 15302798603, 15360502696]
  C := ![![504709887419056, (-306631759395040), 1915616137361, (-101885369769750), (-531378028353676)],
    ![66732071845545, (-40542444497597), 253280224726, (-165523592242154), (-856973039173336)],
    ![62861547428429, (-38190943682206), 228595812359220, (-279104484778305), (-1948387893381717)],
    ![118382273172782, (-204702380742893), 1278834210392, (-112506819902456), (-584928287598438)],
    ![98888953876019, (-60079056637466), 375331018024, (-151531801280731), (-1033642950867820)]]
  y0 := 143387787830363
  hy := 24596623205
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((142824009065174 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((143412384453568 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((142893242404626 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 142858625734900 34616669726 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((142947330951072 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 142920286677849 27044273223 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((143014941634128 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 142981136292600 33805341528 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((143067762480264 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 143041352057196 26410423068 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((143133788537934 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 143100775509099 33013028835 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((143185371395486 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 143159579966710 25791428776 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((143249849967426 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 143217610681456 32239285970 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((143300223851752 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 143275036909589 25186942163 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((143363191207158 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 143331707529455 31483677703 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 143387787830363 24596623205 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0260
#print axioms Run.R_T1b_0260.cover
