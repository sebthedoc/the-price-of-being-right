import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0520

def b0 : BoxData 4 where
  v0 := ![46370449556649, 25844005753250, 39968124666556, 24606598279479]
  sl := ![(-404345563908857), (-254904086824631), (-351916162082995), (-248985980411396)]
  r := ![11959715362, 12935297536, 11896494991, 12059854171]
  C := ![![(-27945464818756), (-185760906030076), (-60895046670821), (-674777873417540)],
    ![(-3822672371351), (-25410315690353), (-87736871856466), (-972212077143899)],
    ![(-18896884836236), (-356359558962787), (-61791810334144), (-684714909527653)],
    ![(-6725886093994), (-44708746223354), (-77007148234626), (-1108739210071827)]]
  y0 := 173634767714629
  hy := 16629945816
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_iii_4_0 : iiiRec (Cert.T1a.progs 12) b0 10 0 4 = true := by decide +kernel
theorem b0_iii_4_1 : iiiRec (Cert.T1a.progs 12) b0 10 1 4 = true := by decide +kernel
theorem b0_iii_2_0 : iiiRec (Cert.T1a.progs 12) b0 11 0 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_0 b0_iii_4_1
theorem b0_iii_4_2 : iiiRec (Cert.T1a.progs 12) b0 10 2 4 = true := by decide +kernel
theorem b0_iii_4_3 : iiiRec (Cert.T1a.progs 12) b0 10 3 4 = true := by decide +kernel
theorem b0_iii_2_1 : iiiRec (Cert.T1a.progs 12) b0 11 1 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_2 b0_iii_4_3
theorem b0_iii_1_0 : iiiRec (Cert.T1a.progs 12) b0 12 0 1 = true := iiiRec_node _ _ _ _ _ b0_iii_2_0 b0_iii_2_1
theorem b0_ok : checkBox (Cert.T1a.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 4 where
  v0 := ![46316697264966, 25810124857670, 39921343454267, 24573505140335]
  sl := ![(-404365558966439), (-254838968769209), (-351914054986526), (-248905166369461)]
  r := ![20122670486, 21726682958, 20011256628, 20274357813]
  C := ![![(-27907070032363), (-185703596246001), (-60833433044290), (-674965000934718)],
    ![(-3816978687632), (-25399537402732), (-87636360655301), (-972351440507314)],
    ![(-18871807851921), (-356341696615294), (-61723732499006), (-684843137712690)],
    ![(-6717900349801), (-44703304672747), (-76915688557461), (-1108833694921724)]]
  y0 := 173672185092715
  hy := 20787432270
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_iii_4_0 : iiiRec (Cert.T1a.progs 12) b1 10 0 4 = true := by decide +kernel
theorem b1_iii_4_1 : iiiRec (Cert.T1a.progs 12) b1 10 1 4 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1a.progs 12) b1 11 0 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_0 b1_iii_4_1
theorem b1_iii_4_2 : iiiRec (Cert.T1a.progs 12) b1 10 2 4 = true := by decide +kernel
theorem b1_iii_4_3 : iiiRec (Cert.T1a.progs 12) b1 10 3 4 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1a.progs 12) b1 11 1 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_2 b1_iii_4_3
theorem b1_iii_1_0 : iiiRec (Cert.T1a.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1a.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 4 where
  v0 := ![46263502278996, 25776605409144, 39875049821378, 24540767295480]
  sl := ![(-404385305954124), (-254774536742081), (-351911979492244), (-248825216975032)]
  r := ![11368338516, 12298978541, 11307871022, 11464295388]
  C := ![![(-27869087790079), (-185646888365564), (-60772435300143), (-675150184603426)],
    ![(-3811345690732), (-25388863578869), (-87536888848222), (-972489359256391)],
    ![(-18846999437001), (-356324027666816), (-61656352032723), (-684970040303267)],
    ![(-6709996652291), (-44697910775704), (-76825183790786), (-1108927205754393)]]
  y0 := 173709212706445
  hy := 16240181460
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_iii_4_0 : iiiRec (Cert.T1a.progs 12) b2 10 0 4 = true := by decide +kernel
theorem b2_iii_4_1 : iiiRec (Cert.T1a.progs 12) b2 10 1 4 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1a.progs 12) b2 11 0 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_0 b2_iii_4_1
theorem b2_iii_4_2 : iiiRec (Cert.T1a.progs 12) b2 10 2 4 = true := by decide +kernel
theorem b2_iii_4_3 : iiiRec (Cert.T1a.progs 12) b2 10 3 4 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1a.progs 12) b2 11 1 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_2 b2_iii_4_3
theorem b2_iii_1_0 : iiiRec (Cert.T1a.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1a.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 4 where
  v0 := ![46211004682941, 25743535314888, 39829365582290, 24508470520850]
  sl := ![(-404404754306005), (-254710959997494), (-351909940695306), (-248746341779018)]
  r := ![19089414128, 20617163990, 18983636243, 19235255672]
  C := ![![(-27831617602382), (-185590931453814), (-60712214885246), (-675332936914269)],
    ![(-3805788161519), (-25378322593499), (-87438718479443), (-972625470218050)],
    ![(-18822524614461), (-356306598350354), (-61589846675230), (-685095283015124)],
    ![(-6702195846101), (-44692579052869), (-76735872029886), (-1109019496156351)]]
  y0 := 173745753114730
  hy := 20300226825
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_iii_4_0 : iiiRec (Cert.T1a.progs 12) b3 10 0 4 = true := by decide +kernel
theorem b3_iii_4_1 : iiiRec (Cert.T1a.progs 12) b3 10 1 4 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1a.progs 12) b3 11 0 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_0 b3_iii_4_1
theorem b3_iii_4_2 : iiiRec (Cert.T1a.progs 12) b3 10 2 4 = true := by decide +kernel
theorem b3_iii_4_3 : iiiRec (Cert.T1a.progs 12) b3 10 3 4 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1a.progs 12) b3 11 1 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_2 b3_iii_4_3
theorem b3_iii_1_0 : iiiRec (Cert.T1a.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1a.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 4 where
  v0 := ![46145379141566, 25702209302596, 39772260654634, 24468113949356]
  sl := ![(-404429010527370), (-254631499486700), (-351907405275168), (-248647778787779)]
  r := ![43125661912, 46442104040, 42878166827, 43469381337]
  C := ![![(-27784797036736), (-185520992048330), (-60636904078921), (-675561384673669)],
    ![(-3798843143654), (-25365135750850), (-87315995191426), (-972795618636888)],
    ![(-18791941092417), (-356284821679141), (-61506698957425), (-685251850264387)],
    ![(-6692443303037), (-44685902119962), (-76624235341265), (-1109134873134912)]]
  y0 := 173791428625086
  hy := 25375283531
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_iii_4_0 : iiiRec (Cert.T1a.progs 12) b4 10 0 4 = true := by decide +kernel
theorem b4_iii_4_1 : iiiRec (Cert.T1a.progs 12) b4 10 1 4 = true := by decide +kernel
theorem b4_iii_2_0 : iiiRec (Cert.T1a.progs 12) b4 11 0 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_0 b4_iii_4_1
theorem b4_iii_4_2 : iiiRec (Cert.T1a.progs 12) b4 10 2 4 = true := by decide +kernel
theorem b4_iii_4_3 : iiiRec (Cert.T1a.progs 12) b4 10 3 4 = true := by decide +kernel
theorem b4_iii_2_1 : iiiRec (Cert.T1a.progs 12) b4 11 1 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_2 b4_iii_4_3
theorem b4_iii_1_0 : iiiRec (Cert.T1a.progs 12) b4 12 0 1 = true := iiiRec_node _ _ _ _ _ b4_iii_2_0 b4_iii_2_1
theorem b4_ok : checkBox (Cert.T1a.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 4 where
  v0 := ![46080433329542, 25661326462129, 39715750973847, 24428193501063]
  sl := ![(-404452954766279), (-254552878032276), (-351904910523177), (-248550276343725)]
  r := ![18129406361, 19584321141, 18028002886, 18267664225]
  C := ![![(-27738482968520), (-185451788557871), (-60562339181518), (-675787460842740)],
    ![(-3791972551247), (-25352074682281), (-87194538989281), (-972964005341830)],
    ![(-18761687088722), (-356263282749070), (-61424399850337), (-685406801811847)],
    ![(-6682790678809), (-44679281320086), (-76513764834708), (-1109249063605815)]]
  y0 := 173836628348875
  hy := 19824440258
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_iii_4_0 : iiiRec (Cert.T1a.progs 12) b5 10 0 4 = true := by decide +kernel
theorem b5_iii_4_1 : iiiRec (Cert.T1a.progs 12) b5 10 1 4 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1a.progs 12) b5 11 0 2 = true := iiiRec_node _ _ _ _ _ b5_iii_4_0 b5_iii_4_1
theorem b5_iii_4_2 : iiiRec (Cert.T1a.progs 12) b5 10 2 4 = true := by decide +kernel
theorem b5_iii_4_3 : iiiRec (Cert.T1a.progs 12) b5 10 3 4 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1a.progs 12) b5 11 1 2 = true := iiiRec_node _ _ _ _ _ b5_iii_4_2 b5_iii_4_3
theorem b5_iii_1_0 : iiiRec (Cert.T1a.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1a.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 4 where
  v0 := ![46016338302832, 25620993929975, 39659985233129, 24388813668645]
  sl := ![(-404476526096879), (-254475302075639), (-351902462454257), (-248454089771921)]
  r := ![40406187941, 43521550403, 40171184027, 40723568778]
  C := ![![(-27692796617380), (-185383502850447), (-60488717798781), (-676010570211041)],
    ![(-3785194401906), (-25339174186360), (-87074669907589), (-973130186871862)],
    ![(-18731841827912), (-356242037847086), (-61343166561861), (-685559729402464)],
    ![(-6673263443569), (-44672734563624), (-76404751110523), (-1109361766576700)]]
  y0 := 173881233339455
  hy := 24780550322
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_iii_4_0 : iiiRec (Cert.T1a.progs 12) b6 10 0 4 = true := by decide +kernel
theorem b6_iii_4_1 : iiiRec (Cert.T1a.progs 12) b6 10 1 4 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1a.progs 12) b6 11 0 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_0 b6_iii_4_1
theorem b6_iii_4_2 : iiiRec (Cert.T1a.progs 12) b6 10 2 4 = true := by decide +kernel
theorem b6_iii_4_3 : iiiRec (Cert.T1a.progs 12) b6 10 3 4 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1a.progs 12) b6 11 1 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_2 b6_iii_4_3
theorem b6_iii_1_0 : iiiRec (Cert.T1a.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1a.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 4 where
  v0 := ![45952907259946, 25581093629471, 39604800766384, 24349859045513]
  sl := ![(-404499795309558), (-254398544909088), (-351900053392154), (-248358937298312)]
  r := ![17219324807, 18605123507, 17122154713, 17350559393]
  C := ![![(-27647604086071), (-185315935517652), (-60415826553180), (-676231363246400)],
    ![(-3778488863987), (-25326397053896), (-86956038731581), (-973294647590459)],
    ![(-18702317878765), (-356221024623465), (-61262762778602), (-685711078595419)],
    ![(-6663833876128), (-44666243231943), (-76296876102647), (-1109473310281629)]]
  y0 := 173925373694715
  hy := 19359804938
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_iii_4_0 : iiiRec (Cert.T1a.progs 12) b7 10 0 4 = true := by decide +kernel
theorem b7_iii_4_1 : iiiRec (Cert.T1a.progs 12) b7 10 1 4 = true := by decide +kernel
theorem b7_iii_2_0 : iiiRec (Cert.T1a.progs 12) b7 11 0 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_0 b7_iii_4_1
theorem b7_iii_4_2 : iiiRec (Cert.T1a.progs 12) b7 10 2 4 = true := by decide +kernel
theorem b7_iii_4_3 : iiiRec (Cert.T1a.progs 12) b7 10 3 4 = true := by decide +kernel
theorem b7_iii_2_1 : iiiRec (Cert.T1a.progs 12) b7 11 1 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_2 b7_iii_4_3
theorem b7_iii_1_0 : iiiRec (Cert.T1a.progs 12) b7 12 0 1 = true := iiiRec_node _ _ _ _ _ b7_iii_2_0 b7_iii_2_1
theorem b7_ok : checkBox (Cert.T1a.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 4 where
  v0 := ![45890307263010, 25541730132494, 39550342780386, 24311431609191]
  sl := ![(-404522703159166), (-254322808094548), (-351897689156155), (-248265068128344)]
  r := ![37878112185, 40806240542, 37655031026, 38171583722]
  C := ![![(-27603023673045), (-185249264131974), (-60343858580270), (-676449258652880)],
    ![(-3771873522681), (-25313777314832), (-86838958041114), (-973456954380209)],
    ![(-18673192563234), (-356200298000929), (-61183400690325), (-685860450633564)],
    ![(-6654526855604), (-44659824870955), (-76190423585850), (-1109583400711445)]]
  y0 := 173968933255825
  hy := 24199756172
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_iii_4_0 : iiiRec (Cert.T1a.progs 12) b8 10 0 4 = true := by decide +kernel
theorem b8_iii_4_1 : iiiRec (Cert.T1a.progs 12) b8 10 1 4 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1a.progs 12) b8 11 0 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_0 b8_iii_4_1
theorem b8_iii_4_2 : iiiRec (Cert.T1a.progs 12) b8 10 2 4 = true := by decide +kernel
theorem b8_iii_4_3 : iiiRec (Cert.T1a.progs 12) b8 10 3 4 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1a.progs 12) b8 11 1 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_2 b8_iii_4_3
theorem b8_iii_1_0 : iiiRec (Cert.T1a.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1a.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 4 where
  v0 := ![45828355863627, 25502788209293, 39496452424272, 24273418756816]
  sl := ![(-404545318407287), (-254247870314231), (-351895362343572), (-248172207309933)]
  r := ![16356518603, 17676727007, 16263441293, 16481248265]
  C := ![![(-27558924736286), (-185183294003427), (-60272605260610), (-676664891702242)],
    ![(-3765329023131), (-25301278557942), (-86723086734269), (-973617580315194)],
    ![(-18644380568126), (-356179797160164), (-61104849411565), (-686008280723516)],
    ![(-6645315299172), (-44653461213303), (-76085082968893), (-1109692358498115)]]
  y0 := 174012039071506
  hy := 18906059509
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_4_0 : iiiRec (Cert.T1a.progs 12) b9 10 0 4 = true := by decide +kernel
theorem b9_iii_4_1 : iiiRec (Cert.T1a.progs 12) b9 10 1 4 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_0 b9_iii_4_1
theorem b9_iii_4_2 : iiiRec (Cert.T1a.progs 12) b9 10 2 4 = true := by decide +kernel
theorem b9_iii_4_3 : iiiRec (Cert.T1a.progs 12) b9 10 3 4 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_2 b9_iii_4_3
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((173618137768813 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((174030945131015 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((173651397660445 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 173634767714629 16629945816 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((173692972524985 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 173672185092715 20787432270 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((173725452887905 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 173709212706445 16240181460 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((173766053341555 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 173745753114730 20300226825 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((173816803908617 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 173791428625086 25375283531 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((173856452789133 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 173836628348875 19824440258 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((173906013889777 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 173881233339455 24780550322 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((173944733499653 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 173925373694715 19359804938 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((173993133011997 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 173968933255825 24199756172 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 174012039071506 18906059509 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0520
#print axioms Run.R_T1a_0520.cover
