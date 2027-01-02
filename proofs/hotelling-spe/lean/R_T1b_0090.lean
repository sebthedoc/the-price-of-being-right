import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0090

def b0 : BoxData 5 where
  v0 := ![103686379650112, 70858894799866, 200556640753941, 93479376335961, 70211669047521]
  sl := ![(-322673999824804), (-355900905983036), (-493480021372758), (-348785624482164), (-361429499295461)]
  r := ![43915759625, 33060046961, 52864118892, 35322819943, 34588425748]
  C := ![![453869263187313, (-289500924716310), 22134899216732, (-119906702648529), (-534197084325379)],
    ![57671069706414, (-36785544568801), 2812579346546, (-192443263625389), (-786733642736001)],
    ![51099280647762, (-32593722905973), 203497396776621, (-283602035978823), (-1589773972796459)],
    ![95827451512408, (-198153708402664), 15150598807975, (-133183560521743), (-572977715571280)],
    ![81748260639107, (-52143202830645), 3986807781788, (-181967586131181), (-1004420611134128)]]
  y0 := 131116282301696
  hy := 39655339232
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
  v0 := ![103605366727750, 70769613272215, 200432811920866, 93391841989256, 70120996757327]
  sl := ![(-322976563197417), (-355648195293240), (-493401528501921), (-348838899747163), (-361203602623216)]
  r := ![24635240257, 18560879540, 29636905826, 19814291360, 19399779341]
  C := ![![454143810743487, (-289599575923305), 22035444996114, (-119822409521446), (-534285876321759)],
    ![57711563145025, (-36801655813185), 2800214260853, (-192292806077232), (-787125774764505)],
    ![51153375119030, (-32619613855938), 203622974839218, (-283581368190441), (-1591519685240211)],
    ![95926297427003, (-198174433428040), 15078964855239, (-133079649886420), (-573116482782516)],
    ![81824554068949, (-52178088961925), 3970197144306, (-181802547840817), (-1004650959600674)]]
  y0 := 131186918374703
  hy := 30980733775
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
  v0 := ![103525345334585, 70681568647822, 200310631710800, 93305446299171, 70031573067248]
  sl := ![(-323275098004857), (-355399012269881), (-493324184553351), (-348891509403478), (-360980928300953)]
  r := ![41628908006, 31356089640, 50188861582, 33480080136, 32793081402]
  C := ![![454415010362512, (-289696975983611), 21937100516218, (-119738977796330), (-534372392292562)],
    ![57751684667589, (-36817640316971), 2787990014949, (-192144248663975), (-787512779852946)],
    ![51206930199672, (-32645252665431), 203747077863370, (-283560874902931), (-1593245329086524)],
    ![96024214987751, (-198195104587062), 15008185419908, (-132976900413678), (-573252661951084)],
    ![81900127935947, (-52212666515543), 3953767586570, (-181639540077286), (-1004877622590457)]]
  y0 := 131256625025696
  hy := 38725917218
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
  v0 := ![103446084723102, 70594501879355, 200189743053108, 93219937734135, 69943135130037]
  sl := ![(-323570475623989), (-355152622785074), (-493247759823865), (-348943605680546), (-360760817955279)]
  r := ![23394779388, 17635755067, 28188061990, 18814678732, 18426079698]
  C := ![![454683642771730, (-289793406563059), 21839585995730, (-119656173305692), (-534456922148070)],
    ![57791545117133, (-36833541290256), 2775871618600, (-191997161403876), (-787895787022637)],
    ![51260095713217, (-32670710709819), 203870062014246, (-283540500376382), (-1594955844407844)],
    ![96121476266800, (-198215773988746), 14938057056158, (-132875020309127), (-573386676641488)],
    ![81975192117134, (-52247030556170), 3937472319974, (-181478092845528), (-1005101283574014)]]
  y0 := 131325605565740
  hy := 30254622826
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
  v0 := ![103367796054927, 70508639898519, 200070463383430, 93135541761435, 69855913702997]
  sl := ![(-323861919420667), (-354909668078955), (-493172451416226), (-348995050291359), (-360543842140745)]
  r := ![39465199776, 29742523126, 47652086003, 31736807577, 31093863143]
  C := ![![454948991071460, (-289888611574624), 21743164931829, (-119574222881969), (-534539280146892)],
    ![57831033597838, (-36849313581552), 2763891615046, (-191851934572498), (-788273788550720)],
    ![51312725544700, (-32695917687894), 203991597974156, (-283520302132429), (-1596646638729724)],
    ![96217812149401, (-198236379284471), 14868767237382, (-132774285342750), (-573518199923308)],
    ![82049538816215, (-52281085032750), 3921355338892, (-181318636292104), (-1005321375812455)]]
  y0 := 131393678467098
  hy := 37818278532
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
  v0 := ![103269836111366, 70401395011572, 199921389386334, 93030029292968, 69746960664074]
  sl := ![(-324226156614810), (-354606243788878), (-493078470582231), (-349059403326131), (-360272955238325)]
  r := ![89293828740, 66985467663, 108323439016, 71757178513, 70286209200]
  C := ![![455281025108011, (-290007677167310), 21622373725530, (-119471456503181), (-534640745022796)],
    ![57880606554053, (-36869140891153), 2748887033180, (-191670297071357), (-788746339920394)],
    ![51378741345822, (-32727543235405), 204143756134092, (-283494926926928), (-1598764037376810)],
    ![96338726533380, (-198262425648699), 14782037168737, (-132648094542151), (-573681586078057)],
    ![82142848958462, (-52323851662162), 3901158363976, (-181119129578460), (-1005595615670184)]]
  y0 := 131478769593795
  hy := 47272848165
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
  v0 := ![103172788199187, 70295357512971, 199773896186426, 92925596753659, 69639223113215]
  sl := ![(-324586524002705), (-354306274203772), (-492985637882522), (-349123137758740), (-360005254061571)]
  r := ![37454901000, 28249726157, 45316227020, 30117908903, 29519482346]
  C := ![![455609980292229, (-290125566102956), 21502551067891, (-119369402138144), (-534739528470467)],
    ![57929894591952, (-36888883452453), 2734006212994, (-191490438742797), (-789214025408183)],
    ![51444318966496, (-32758966678831), 204294590694063, (-283469677681913), (-1600863668593447)],
    ![96458921749189, (-198288516894112), 14696081486245, (-132522921609265), (-573842155805974)],
    ![82235598425026, (-52366389190099), 3881115935166, (-180921498342685), (-1005866039910265)]]
  y0 := 131562974354588
  hy := 36931912628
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
  v0 := ![103076911556956, 70190803176297, 199628370887749, 92822519627389, 69532981619672]
  sl := ![(-324942074060810), (-354010538017812), (-492894191616457), (-349186084066922), (-359741430118560)]
  r := ![83572393808, 62756188191, 101582837946, 67157006492, 65810249712]
  C := ![![455934975945185, (-290241964567519), 21384022547378, (-119268341718227), (-534835425004282)],
    ![57978758993198, (-36908484326053), 2719289273672, (-191312837744042), (-789675614800176)],
    ![51509276541933, (-32790100355845), 204443696352414, (-283444626754868), (-1602939872968519)],
    ![96578061826505, (-198314572439294), 14611130733057, (-132399107454243), (-573999524824584)],
    ![82327527775907, (-52408577232160), 3861282426469, (-180726270607406), (-1006131969309611)]]
  y0 := 131646071158001
  hy := 46164890785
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
  v0 := ![102981930310016, 70087423853827, 199484388030291, 92720497920340, 69427923430642]
  sl := ![(-325293844677181), (-353718162208724), (-492803859194430), (-349248424070971), (-359480701232188)]
  r := ![35543805833, 26826247711, 43085224545, 28578128770, 28019684581]
  C := ![![456256945358418, (-290357208614322), 21266452501952, (-119167993531112), (-534928767759517)],
    ![58027333500065, (-36927995836152), 2704694239174, (-191136980772209), (-790132454820547)],
    ![51573794461819, (-32821030232907), 204591499778593, (-283419706819224), (-1604998574209579)],
    ![96696475042617, (-198340656652134), 14526941397557, (-132276302162152), (-574154189621988)],
    ![82418890146088, (-52450530612984), 3841601602751, (-180532884689465), (-1006394211279452)]]
  y0 := 131728302369711
  hy := 36066320925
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
  v0 := ![102888098078996, 69985488483510, 199342325532846, 92619800742822, 69324322210837]
  sl := ![(-325640911055910), (-353429906001741), (-492714872606814), (-349309991978994), (-359223741158979)]
  r := ![78260793916, 58824404226, 95309115703, 62886404065, 61652063772]
  C := ![![456575027068403, (-290470991672529), 21150160121222, (-119068634339012), (-535019363324253)],
    ![58075481765320, (-36947361945193), 2690260451476, (-190963335150755), (-790583343568890)],
    ![51637694121706, (-32851670218414), 204737603968185, (-283394989003496), (-1607034225421401)],
    ![96813831080353, (-198366689589716), 14443739195372, (-132154839784288), (-574305779785602)],
    ![82509430530993, (-52492130948464), 3822126843963, (-180341856998932), (-1006652106754010)]]
  y0 := 131809451591792
  hy := 45082901156
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((131076626962464 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((131854534492948 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((131155937640928 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 131116282301696 39655339232 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((131217899108478 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 131186918374703 30980733775 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((131295350942914 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 131256625025696 38725917218 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((131355860188566 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 131325605565740 30254622826 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((131431496745630 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 131393678467098 37818278532 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((131526042441960 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 131478769593795 47272848165 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((131599906267216 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 131562974354588 36931912628 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((131692236048786 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 131646071158001 46164890785 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((131764368690636 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 131728302369711 36066320925 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 131809451591792 45082901156 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0090
#print axioms Run.R_T1b_0090.cover
