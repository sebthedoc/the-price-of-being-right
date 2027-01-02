import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0240

def b0 : BoxData 5 where
  v0 := ![90844718807153, 58274742720755, 182377703375195, 80336905508720, 57340510620822]
  sl := ![(-366322886997452), (-320508320681915), (-483074335315477), (-357000488982382), (-330585042618357)]
  r := ![23479801387, 18550041790, 32666129312, 18868244232, 18876666521]
  C := ![![497015199868784, (-304218224549658), 5208968138397, (-104883855469131), (-534185995620213)],
    ![65205102093220, (-39911415980066), 683382116592, (-169496585946488), (-846268164400683)],
    ![60883716790334, (-37266337590540), 224453502851916, (-279804355505329), (-1887819196162006)],
    ![114457940555922, (-203423509726789), 3483113420757, (-115790844433953), (-584753211503798)],
    ![95958753898412, (-58735430523412), 1005695785137, (-156144681011336), (-1030823611103268)]]
  y0 := 141600150988928
  hy := 27426151356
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
  v0 := ![90764381666414, 58204498031449, 182271803101174, 80258633547832, 57268053464354]
  sl := ![(-366567035353205), (-320311461938448), (-483019898637826), (-357049494783997), (-330418374357162)]
  r := ![39896870752, 31509620327, 55653062866, 32063112930, 32090281603]
  C := ![![497279825814938, (-304302485197495), 5097084889175, (-104782154315828), (-534103164249646)],
    ![65256899420339, (-39932922348799), 668878845838, (-169359468880434), (-846633581317097)],
    ![60950681193883, (-37297800552000), 224593202870516, (-279780014264556), (-1889853074141246)],
    ![114589987869633, (-203466069691889), 3408068877956, (-115678701119331), (-584768340270800)],
    ![96057767985596, (-58781024290777), 984585684498, (-155986226746614), (-1030929611416552)]]
  y0 := 141661859829479
  hy := 34282689195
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
  v0 := ![90684828702522, 58135027531110, 182167017696124, 80181166344931, 57196387023622]
  sl := ![(-366808421810798), (-320116769887028), (-482966097129615), (-357097976221355), (-330253595473712)]
  r := ![22285883580, 17620946961, 31063497218, 17910395021, 17922620792]
  C := ![![497541772763231, (-304385806975218), 4986237558481, (-104681381567421), (-534020206117426)],
    ![65308224306134, (-39954226249463), 654502473439, (-169223775126903), (-846995462598476)],
    ![61017042489593, (-37328969614526), 224731672280188, (-279755934033282), (-1891869647039174)],
    ![114720902853712, (-203508300950414), 3333732093968, (-115567636422973), (-584782673036786)],
    ![96155904881196, (-58826201748136), 963650110674, (-155829365419418), (-1031033902440626)]]
  y0 := 141722925869607
  hy := 26783350933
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
  v0 := ![90606271171443, 58066512512631, 182063622482165, 80104708137459, 57125698592672]
  sl := ![(-367046417499820), (-319924752470443), (-482913069741800), (-357145805714941), (-330091133793200)]
  r := ![37798483801, 29876107970, 52822342096, 30379241978, 30411804493]
  C := ![![497800347831409, (-304467972192206), 4876722694781, (-104581807447747), (-533937374119333)],
    ![65358939010407, (-39975270631736), 640291680324, (-169089862261295), (-847352848321172)],
    ![61082622469745, (-37359761359275), 224868539496946, (-279732178481389), (-1893863484291948)],
    ![114850332150450, (-203550088004364), 3260301326765, (-115457946170173), (-584796194485077)],
    ![96252900475502, (-58870841599571), 942945713542, (-155674512138756), (-1031136230479209)]]
  y0 := 141783188409206
  hy := 33479188666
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
  v0 := ![90528481809980, 57998751650512, 181961315470977, 80029036290514, 57055780724818]
  sl := ![(-367281722854823), (-319734845342234), (-482860659245744), (-357193122790763), (-329930509807802)]
  r := ![21154620711, 16739777407, 29541210008, 17002768367, 17018329428]
  C := ![![498056301762504, (-304549222067351), 4768225608889, (-104483146437537), (-533854460522062)],
    ![65409188848873, (-39996115920002), 626205849062, (-168957340165832), (-847706773335910)],
    ![61147608924880, (-37390264240107), 225004196650122, (-279708678591019), (-1895840279575610)],
    ![114978644620597, (-203591548478602), 3187564980856, (-115349313885852), (-584808965979084)],
    ![96349031962949, (-58915071704585), 922413630691, (-155521217501980), (-1031236914322668)]]
  y0 := 141842823214017
  hy := 26155616145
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
  v0 := ![90451667141055, 57931921811557, 181860365483860, 79954350299401, 56986816176006]
  sl := ![(-367513724831932), (-319547544084095), (-482809001072458), (-357239802972522), (-329772140710025)]
  r := ![35814684662, 28330252532, 50139645327, 28787209696, 28824370758]
  C := ![![498308957681846, (-304629344342141), 4661036418550, (-104385662934788), (-533771716546606)],
    ![65458839062750, (-40016706337867), 612282858022, (-168826558018536), (-848056298845072)],
    ![61211827452217, (-37420396674183), 225138279828380, (-279685496442042), (-1897794711636835)],
    ![115105494188003, (-203632569134113), 3115716979881, (-115242028794554), (-584820975290798)],
    ![96444040818715, (-58958773402323), 902109383502, (-155369887099212), (-1031335708861509)]]
  y0 := 141901673350343
  hy := 32694520181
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
  v0 := ![90375604894924, 57865826656666, 181760477685159, 79880432681036, 56918602589460]
  sl := ![(-367743106207686), (-319362298329982), (-482757942123877), (-357285982471246), (-329615559222547)]
  r := ![20082631275, 15904005466, 28095191643, 16142655917, 16161132223]
  C := ![![498559049297208, (-304708574255205), 4554846977812, (-104289077256202), (-533688933190232)],
    ![65508032010997, (-40037101050463), 598482891943, (-168697134784090), (-848402436963152)],
    ![61275462053550, (-37450245272823), 225271173308850, (-279662564629172), (-1899732363785489)],
    ![115231242611889, (-203673265585053), 3044550224682, (-115135781242156), (-584832278374453)],
    ![96538198742207, (-59002071953903), 881975211169, (-155220081673789), (-1031432921691893)]]
  y0 := 141959910464415
  hy := 25542593891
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
  v0 := ![90300496961940, 57800638738611, 181661914550005, 79807478297614, 56851318296417]
  sl := ![(-367969269352048), (-319179591613248), (-482707614407357), (-357331539839451), (-329461172185193)]
  r := ![33939001847, 26867214796, 47597079655, 27281836251, 27322888548]
  C := ![![498805915381855, (-304786704840806), 4449941098301, (-104193648084441), (-533606359841407)],
    ![65556635859394, (-40057245529531), 584843040512, (-168569411439030), (-848744269573810)],
    ![61338342060451, (-37479730252780), 225402520715933, (-279639943680534), (-1901648022259175)],
    ![115355550974843, (-203713526820993), 2974254391293, (-115030853989589), (-584842865891847)],
    ![96631252693075, (-59044851283319), 862065523842, (-155072197508753), (-1031528315970938)]]
  y0 := 142017381300669
  hy := 31928242363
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
  v0 := ![90226125964799, 57736166575048, 181564388224088, 79735274700212, 56784765899677]
  sl := ![(-368192879836273), (-318998887181483), (-482657868834995), (-357376608046690), (-329308524213383)]
  r := ![19046356118, 15084442813, 26675893587, 15307204248, 15323167481]
  C := ![![499050272970267, (-304863965504334), 4346017065939, (-104099101480655), (-533523786535442)],
    ![65604790054203, (-40077197699870), 571324278586, (-168443015824907), (-849082786543982)],
    ![61400647743025, (-37508936412482), 225532698606371, (-279617567773595), (-1903547161695292)],
    ![115478774025853, (-203753466453473), 2904626793088, (-114926944076977), (-584852788696135)],
    ![96723468952364, (-59087234090963), 842323648561, (-154925805277566), (-1031622188526694)]]
  y0 := 142074253482377
  hy := 24943939345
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
  v0 := ![90152689259909, 57672578513747, 181468154987280, 79664012224485, 56719119416161]
  sl := ![(-368413355042494), (-318820656823909), (-482608834083781), (-357421068601475), (-329158012066080)]
  r := ![32142101661, 25453262885, 45137074475, 25835584422, 25874774200]
  C := ![![499291476131381, (-304940154437086), 4243352509250, (-104005690521464), (-533441460683314)],
    ![65652365629527, (-40096904255902), 557962920959, (-168318280908225), (-849417090002821)],
    ![61462212097314, (-37537785732333), 225661358004939, (-279595495922293), (-1905424674016900)],
    ![115600579883990, (-203792975669792), 2835852943907, (-114824327936518), (-584862040150557)],
    ![96814599864558, (-59129106835973), 822802901524, (-154781292163656), (-1031714310475502)]]
  y0 := 142130377345903
  hy := 31179924181
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((141572724837572 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((142161557270084 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((141627577140284 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 141600150988928 27426151356 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((141696142518674 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 141661859829479 34282689195 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((141749709220540 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 141722925869607 26783350933 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((141816667597872 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 141783188409206 33479188666 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((141868978830162 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 141842823214017 26155616145 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((141934367870524 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 141901673350343 32694520181 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((141985453058306 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 141959910464415 25542593891 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((142049309543032 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 142017381300669 31928242363 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((142099197421722 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 142074253482377 24943939345 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 142130377345903 31179924181 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0240
#print axioms Run.R_T1b_0240.cover
