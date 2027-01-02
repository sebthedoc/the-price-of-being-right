import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0880

def b0 : BoxData 4 where
  v0 := ![29332477057445, 15594337169493, 25238263276507, 14698002436789]
  sl := ![(-408628849026970), (-234626203351481), (-351609032037182), (-224497887150862)]
  r := ![6943946992, 7537301773, 6848062978, 6921508347]
  C := ![![(-16494008605757), (-167997392146962), (-40244534107551), (-734034999559260)],
    ![(-2128348089730), (-21677988486724), (-55735467633519), (-1016579887605882)],
    ![(-11353804929723), (-351078630825783), (-39790732218521), (-725757938417895)],
    ![(-4180810808903), (-42583057263006), (-48319806599073), (-1139156931693048)]]
  y0 := 185423033326594
  hy := 9996742251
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
  v0 := ![29299823347628, 15575589723501, 25210166197984, 14680064611331]
  sl := ![(-408633144014526), (-234587714682589), (-351608905384225), (-224452726362925)]
  r := ![11644339310, 12615257141, 11481708702, 11595601893]
  C := ![![(-16473417489156), (-167964145929193), (-40202884719378), (-734148701742032)],
    ![(-2125360781998), (-21670330930099), (-55673857956003), (-1016665615531540)],
    ![(-11340079264600), (-351069188528180), (-39747765842825), (-725837732648840)],
    ![(-4175951157890), (-42578297438206), (-48265346410027), (-1139216460401294)]]
  y0 := 185445525996658
  hy := 12495927813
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
  v0 := ![29259005728681, 15552159741121, 25175044863999, 14657647404059]
  sl := ![(-408638492030369), (-234539603762840), (-351608748438323), (-224396282326341)]
  r := ![26331992011, 28441777877, 25961669907, 26225865802]
  C := ![![(-16447685452375), (-167922592106345), (-40150811685318), (-734290833151624)],
    ![(-2121628236626), (-21660756707188), (-55596843454621), (-1016772782101004)],
    ![(-11322925677057), (-351057388941003), (-39694052987916), (-725937484604322)],
    ![(-4169876847112), (-42572344355608), (-48197272854610), (-1139290880460988)]]
  y0 := 185473641834237
  hy := 15619909766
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
  v0 := ![29218612768508, 15528978551915, 25140289392604, 14635469259253]
  sl := ![(-408643761676673), (-234491993899884), (-351608594619066), (-224340433839598)]
  r := ![11057685910, 11981911948, 10902981785, 11011663753]
  C := ![![(-16422228960830), (-167881475459164), (-40099268725525), (-734431488054019)],
    ![(-2117936312135), (-21651279729309), (-55520628561680), (-1016878839645608)],
    ![(-11305954593883), (-351045715858694), (-39640894301286), (-726036207512019)],
    ![(-4163866088998), (-42566449676397), (-48129910238872), (-1139364535354688)]]
  y0 := 185501464798507
  hy := 12203054504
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
  v0 := ![29178750785084, 15506106991980, 25105991244879, 14613588343758]
  sl := ![(-408648939887324), (-234445010378922), (-351608444271265), (-224285327595005)]
  r := ![24667821848, 26648998970, 24319747421, 24566785181]
  C := ![![(-16397114741159), (-167840904040318), (-40048391921383), (-734570296164438)],
    ![(-2114294664550), (-21641925028122), (-55445413939669), (-1016983508815422)],
    ![(-11289210540433), (-351034199872556), (-39588429865853), (-726133641229124)],
    ![(-4157934693441), (-42560629043836), (-48063435769506), (-1139437230907326)]]
  y0 := 185528921671141
  hy := 15253818130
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
  v0 := ![29139303534451, 15483478189178, 25072050383897, 14591940645835]
  sl := ![(-408654042549430), (-234398516161219), (-351608296898076), (-224230802595072)]
  r := ![10501650783, 11381588766, 10354483761, 10458266848]
  C := ![![(-16372269285099), (-167800759370520), (-39998033314396), (-734707662202510)],
    ![(-2110692614034), (-21632665409124), (-55370980307294), (-1017087094649522)],
    ![(-11272644547445), (-351022807269740), (-39536506847696), (-726230069598693)],
    ![(-4152065352719), (-42554865609033), (-47997655500590), (-1139509178808295)]]
  y0 := 185556092534684
  hy := 11917045413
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
  v0 := ![29100374844717, 15461151533697, 25038556127073, 14570582945596]
  sl := ![(-408659056999085), (-234352633596945), (-351608152830806), (-224177002062973)]
  r := ![23121204195, 24982707737, 22793928862, 23025170561]
  C := ![![(-16347757723462), (-167761146951179), (-39948325848228), (-734843224544678)],
    ![(-2107139582687), (-21623525327299), (-55297523634641), (-1017189324313521)],
    ![(-11256300080564), (-351011567909392), (-39485262068820), (-726325238531392)],
    ![(-4146273504760), (-42549174663482), (-47932742477539), (-1139580189389901)]]
  y0 := 185582905886863
  hy := 14896306766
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
  v0 := ![29061851192905, 15439061750274, 25005410782207, 14549452766323]
  sl := ![(-408663998609346), (-234307228859317), (-351608011594287), (-224123768822939)]
  r := ![9974599560, 10812526331, 9834598911, 9933775711]
  C := ![![(-16323508317639), (-167721951106531), (-39899124954421), (-734977378449944)],
    ![(-2103625151671), (-21614478209552), (-55224829763006), (-1017290495742099)],
    ![(-11240129342166), (-351000448891305), (-39434546243687), (-726419425279578)],
    ![(-4140542249048), (-42543539730302), (-47868507311381), (-1139650469442028)]]
  y0 := 185609439933289
  hy := 11637739660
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
  v0 := ![29023833975508, 15417266818003, 24972701573293, 14528605534989]
  sl := ![(-408668855104636), (-234262421432238), (-351607873506924), (-224071242711800)]
  r := ![21682957131, 23433028873, 21375133531, 21591820467]
  C := ![![(-16299584641489), (-167683274847369), (-39850560510030), (-735109770753779)],
    ![(-2100158514986), (-21605547947219), (-55153090079531), (-1017390342465142)],
    ![(-11224174763770), (-350989479360334), (-39384493008764), (-726512381667490)],
    ![(-4134886660318), (-42537975756753), (-47805118984140), (-1139719833700692)]]
  y0 := 185635624847524
  hy := 14547174575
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
  v0 := ![28986212326947, 15395703019703, 24940333097894, 14507980272301]
  sl := ![(-408673641362589), (-234218080625487), (-351607738114147), (-224019270283564)]
  r := ![9474986323, 10273058743, 9341799128, 9436643866]
  C := ![![(-16275916682426), (-167645005234564), (-39802491260866), (-735240787475154)],
    ![(-2096729508208), (-21596708574853), (-55082095428888), (-1017489155477449)],
    ![(-11208389690817), (-350978627208818), (-39334956545333), (-726604378508510)],
    ![(-4129290235669), (-42532466630359), (-47742392556488), (-1139788484168344)]]
  y0 := 185661537002235
  hy := 11364980136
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

theorem cover (y x : ℝ) (h1 : ((185413036584343 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((185672901982371 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((185433030068845 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 185423033326594 9996742251 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((185458021924471 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 185445525996658 12495927813 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((185489261744003 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 185473641834237 15619909766 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((185513667853011 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 185501464798507 12203054504 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((185544175489271 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 185528921671141 15253818130 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((185568009580097 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 185556092534684 11917045413 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((185597802193629 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 185582905886863 14896306766 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((185621077672949 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 185609439933289 11637739660 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((185650172022099 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 185635624847524 14547174575 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 185661537002235 11364980136 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0880
#print axioms Run.R_T1a_0880.cover
