import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0050

def b0 : BoxData 5 where
  v0 := ![107265685335126, 74957832881679, 206169826457681, 97418683509848, 74366587325287]
  sl := ![(-308975933496046), (-367531170057639), (-497147807219579), (-346415529713320), (-371896992376871)]
  r := ![41373566972, 30835893291, 48022748750, 33382115305, 32468697285]
  C := ![![441766894386895, (-285108478672279), 26415075607928, (-123443379461422), (-529039075552297)],
    ![56021665322136, (-36155384153104), 3349767816396, (-199144836060991), (-769036479984139)],
    ![48844177356304, (-31523161366317), 198007022568374, (-284422018900284), (-1513862156064087)],
    ![91765034895024, (-197457806940859), 18294310025462, (-137646823746870), (-565911571399505)],
    ![78613155329106, (-50735529086251), 4700606741205, (-189263012305885), (-993335872466281)]]
  y0 := 127926315197578
  hy := 39827295816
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
  v0 := ![107167257274817, 74840877246646, 206011569566605, 97308386923252, 74248236767492]
  sl := ![(-309361266511066), (-367198595690094), (-497041511870853), (-346481224126280), (-371595861108953)]
  r := ![93090783708, 69049798571, 108490073883, 75043995182, 72957937521]
  C := ![![442098580780696, (-285229874288690), 26300465969532, (-123351405719008), (-529213869033740)],
    ![56063001888649, (-36170310596130), 3335190695972, (-198959286823685), (-769533859491693)],
    ![48902397407918, (-31550485053458), 198156609396769, (-284402255781889), (-1515920336009170)],
    ![91868284534868, (-197470757141310), 18208376458197, (-137527834405710), (-566131137475311)],
    ![78692733686471, (-50770392651316), 4681434535971, (-189062489236562), (-993665132623434)]]
  y0 := 128015926613164
  hy := 49784119770
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1b.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1b.progs 12) b1 = true := by decide +kernel
theorem b1_iii_4_0 : iiiRec (Cert.T1b.progs 12) b1 10 0 4 = true := by decide +kernel
theorem b1_iii_4_1 : iiiRec (Cert.T1b.progs 12) b1 10 1 4 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1b.progs 12) b1 11 0 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_0 b1_iii_4_1
theorem b1_iii_4_2 : iiiRec (Cert.T1b.progs 12) b1 10 2 4 = true := by decide +kernel
theorem b1_iii_4_3 : iiiRec (Cert.T1b.progs 12) b1 10 3 4 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1b.progs 12) b1 11 1 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_2 b1_iii_4_3
theorem b1_iii_1_0 : iiiRec (Cert.T1b.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1b.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 5 where
  v0 := ![107069733742707, 74725244077456, 205854994469448, 97199218663261, 74131213341145]
  sl := ![(-309742574052272), (-366869820933388), (-496936507394266), (-346546279319433), (-371298267560296)]
  r := ![39260983140, 29278691618, 45653936022, 31671341163, 30815816682]
  C := ![![442427303384318, (-285350135935802), 26186731206009, (-123259961639402), (-529385182877635)],
    ![56104203495571, (-36185248902065), 3320739215748, (-198775504245508), (-770026016363898)],
    ![48960308779188, (-31577686681476), 198304893242152, (-284382499521764), (-1517961108029338)],
    ![91971085066512, (-197483957999632), 18123206104933, (-137409706508209), (-566347233164672)],
    ![78771977105746, (-50805170031586), 4662417023667, (-188863792485534), (-993989964390678)]]
  y0 := 128104604576504
  hy := 38893843570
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
  v0 := ![106973375647555, 74611233890559, 205700511974278, 97091466728075, 74015821549384]
  sl := ![(-310118851630159), (-366545699056170), (-496833063854848), (-346610523072042), (-371004980981182)]
  r := ![87147838410, 64701330551, 101756443983, 70245031381, 68325216836]
  C := ![![442752178154047, (-285468941086476), 26074181735648, (-123169303706645), (-529552621118991)],
    ![56145150318979, (-36200153041649), 3306452063310, (-198593978871389), (-770511659206772)],
    ![49017748067559, (-31604688414251), 198451475615339, (-284362810218401), (-1519978975493004)],
    ![92073143174358, (-197497360303567), 18039027451697, (-137292765506853), (-566559330217235)],
    ![78850658696194, (-50839759017836), 4643605398831, (-188667455172260), (-994309546648987)]]
  y0 := 128192115724536
  hy := 48617304462
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1b.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1b.progs 12) b3 = true := by decide +kernel
theorem b3_iii_4_0 : iiiRec (Cert.T1b.progs 12) b3 10 0 4 = true := by decide +kernel
theorem b3_iii_4_1 : iiiRec (Cert.T1b.progs 12) b3 10 1 4 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1b.progs 12) b3 11 0 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_0 b3_iii_4_1
theorem b3_iii_4_2 : iiiRec (Cert.T1b.progs 12) b3 10 2 4 = true := by decide +kernel
theorem b3_iii_4_3 : iiiRec (Cert.T1b.progs 12) b3 10 3 4 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1b.progs 12) b3 11 1 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_2 b3_iii_4_3
theorem b3_iii_1_0 : iiiRec (Cert.T1b.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1b.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 5 where
  v0 := ![106877906120752, 74498510461531, 205547670304716, 96984817539576, 73901721459964]
  sl := ![(-310491195746186), (-366225273029723), (-496730873398653), (-346674141720914), (-370715132339647)]
  r := ![37259403927, 27802239663, 43404104446, 30051018968, 29249524620]
  C := ![![443074134139188, (-285586630402027), 25962500176019, (-123079182969818), (-529716725974139)],
    ![56185950679516, (-36215059950796), 3292288224499, (-198414187959632), (-770992208060479)],
    ![49074872059287, (-31631562912268), 198596775929357, (-284343138329412), (-1521979699727734)],
    ![92174734264135, (-197510989022944), 17955599252161, (-137176684538434), (-566768086862781)],
    ![78928990028805, (-50874250078161), 4624945939345, (-188472914611318), (-994624844555636)]]
  y0 := 128278715298108
  hy := 37982269110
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
  v0 := ![106783580468559, 74387366834207, 205396870506090, 96879552434735, 73789210054063]
  sl := ![(-310858625647444), (-365909374699245), (-496630198943808), (-346736966796207), (-370429471104944)]
  r := ![81629499891, 60658591422, 95488881046, 65789590720, 64021062821]
  C := ![![443392306121243, (-285702888530148), 25851991048424, (-122989851636343), (-529877118257224)],
    ![56226486423495, (-36229924067968), 3278285625703, (-198236611134255), (-771466401724273)],
    ![49131519974814, (-31658233534712), 198740403872575, (-284323543262067), (-1523957894033902)],
    ![92275569319186, (-197524794567351), 17873145235835, (-137061782878027), (-566972992417942)],
    ![79006747543734, (-50908542333715), 4606488885956, (-188280692420056), (-994935060655127)]]
  y0 := 128364175403605
  hy := 47477836387
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1b.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1b.progs 12) b5 = true := by decide +kernel
theorem b5_iii_4_0 : iiiRec (Cert.T1b.progs 12) b5 10 0 4 = true := by decide +kernel
theorem b5_iii_4_1 : iiiRec (Cert.T1b.progs 12) b5 10 1 4 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1b.progs 12) b5 11 0 2 = true := iiiRec_node _ _ _ _ _ b5_iii_4_0 b5_iii_4_1
theorem b5_iii_4_2 : iiiRec (Cert.T1b.progs 12) b5 10 2 4 = true := by decide +kernel
theorem b5_iii_4_3 : iiiRec (Cert.T1b.progs 12) b5 10 3 4 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1b.progs 12) b5 11 1 2 = true := iiiRec_node _ _ _ _ _ b5_iii_4_2 b5_iii_4_3
theorem b5_iii_1_0 : iiiRec (Cert.T1b.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1b.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 5 where
  v0 := ![106690127557317, 74277475325231, 205247671603776, 96775365057282, 73677955967520]
  sl := ![(-311222212173493), (-365597071557497), (-496530740967507), (-346799180472320), (-370147151075714)]
  r := ![35362943381, 26402283292, 41267244026, 28516284995, 27765201678]
  C := ![![443707604591697, (-285818049096005), 25742342437128, (-122901063849449), (-530034317476495)],
    ![56266865270629, (-36244782586492), 3264404077530, (-198060736766200), (-771935626503211)],
    ![49187846829998, (-31684772302066), 198882770561468, (-284303975292838), (-1525919208507398)],
    ![92375921267919, (-197538803811665), 17791429017250, (-136947738841048), (-567174682424210)],
    ![79084141024576, (-50942725948719), 4588181537871, (-188090237366339), (-995241131387619)]]
  y0 := 128448745299668
  hy := 37092059676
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
  v0 := ![106597797198210, 74169121701415, 205100465115742, 96672530235119, 73568248854411]
  sl := ![(-311580997756278), (-365289174597261), (-496432755447084), (-346860617956746), (-369868902486740)]
  r := ![76501800653, 56897693252, 89651581252, 61650162118, 60019573733]
  C := ![![444019182814576, (-285931803780694), 25633853040372, (-122813067555067), (-530187960503498)],
    ![56306970756554, (-36259590434343), 3250680757468, (-197887033782436), (-772398650668434)],
    ![49243694465992, (-31711103773115), 199023493718323, (-284284493113985), (-1527858364562989)],
    ![92475505414922, (-197552966872023), 17710669654541, (-136834865596235), (-567372663120380)],
    ![79160950261817, (-50976701398073), 4570073195227, (-187902059784161), (-995542282211542)]]
  y0 := 128532202433939
  hy := 46365074595
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T1b.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T1b.progs 12) b7 = true := by decide +kernel
theorem b7_iii_4_0 : iiiRec (Cert.T1b.progs 12) b7 10 0 4 = true := by decide +kernel
theorem b7_iii_4_1 : iiiRec (Cert.T1b.progs 12) b7 10 1 4 = true := by decide +kernel
theorem b7_iii_2_0 : iiiRec (Cert.T1b.progs 12) b7 11 0 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_0 b7_iii_4_1
theorem b7_iii_4_2 : iiiRec (Cert.T1b.progs 12) b7 10 2 4 = true := by decide +kernel
theorem b7_iii_4_3 : iiiRec (Cert.T1b.progs 12) b7 10 3 4 = true := by decide +kernel
theorem b7_iii_2_1 : iiiRec (Cert.T1b.progs 12) b7 11 1 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_2 b7_iii_4_3
theorem b7_iii_1_0 : iiiRec (Cert.T1b.progs 12) b7 12 0 1 = true := iiiRec_node _ _ _ _ _ b7_iii_2_0 b7_iii_2_1
theorem b7_ok : checkBox (Cert.T1b.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 5 where
  v0 := ![106506323893009, 74061986588208, 204954820605293, 96570748670332, 73459765688274]
  sl := ![(-311936028156670), (-364984775161818), (-496335950948634), (-346921457361039), (-369593901324460)]
  r := ![33565851340, 25074731531, 39237561735, 27062425966, 26358407952]
  C := ![![444327932987416, (-286044479274433), 25526216369278, (-122725620054624), (-530338545079591)],
    ![56346909910807, (-36274384992619), 3237076283845, (-197715001473995), (-772856827630716)],
    ![49299216074990, (-31737299287028), 199162976295766, (-284265046902109), (-1529780902779309)],
    ![92574592075547, (-197567312356165), 17630635541341, (-136722846649260), (-567567548208134)],
    ![79237383133931, (-51010558452232), 4552112159173, (-187715619720801), (-995839421784004)]]
  y0 := 128614790223060
  hy := 36222714526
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
  v0 := ![106415952063834, 73956348665421, 204811120292575, 96470288830514, 73352788985461]
  sl := ![(-312286368451579), (-364684663945807), (-496240576708160), (-346981537497501), (-369322859119006)]
  r := ![71733943121, 53396780517, 84211711746, 57801774641, 56297082342]
  C := ![![444633026516822, (-286155774151766), 25419725374194, (-122638965051589), (-530485723442717)],
    ![56386567973913, (-36289121698264), 3223627097426, (-197545098291274), (-773308954430328)],
    ![49354256113656, (-31763284604666), 199300843907856, (-284245694613529), (-1531681650882650)],
    ![92672900891458, (-197581790165655), 17551541148664, (-136611989135790), (-567758860228994)],
    ![79313222795841, (-51044198959783), 4534346802365, (-187531416443217), (-996131797753701)]]
  y0 := 128696291330743
  hy := 45278393157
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

theorem cover (y x : ℝ) (h1 : ((127886487901762 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((128741569723900 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((127966142493394 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 127926315197578 39827295816 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((128065710732934 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 128015926613164 49784119770 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((128143498420074 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 128104604576504 38893843570 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((128240733028998 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 128192115724536 48617304462 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((128316697567218 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 128278715298108 37982269110 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((128411653239992 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 128364175403605 47477836387 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((128485837359344 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 128448745299668 37092059676 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((128578567508534 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 128532202433939 46365074595 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((128651012937586 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 128614790223060 36222714526 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 128696291330743 45278393157 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0050
#print axioms Run.R_T1b_0050.cover
