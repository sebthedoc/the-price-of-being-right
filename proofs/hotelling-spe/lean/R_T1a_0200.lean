import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0200

def b0 : BoxData 4 where
  v0 := ![70107233426513, 41919029510427, 60982583961205, 40570427946569]
  sl := ![(-391444188648604), (-285458218693770), (-354309411293888), (-288196006045810)]
  r := ![21296132743, 22781877383, 21495845590, 21788411363]
  C := ![![(-46411331157876), (-211836783309286), (-85687287291291), (-591356105513359)],
    ![(-6419136926513), (-29299080293750), (-131873448020782), (-910101966200468)],
    ![(-30947421317406), (-365238130381372), (-90968966144815), (-627806705551312)],
    ![(-10105885579236), (-46126629859307), (-118167937382519), (-1066933831334285)]]
  y0 := 156870227652177
  hy := 27545078906
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_iii_2_0 : iiiRec (Cert.T1a.progs 12) b0 11 0 2 = true := by decide +kernel
theorem b0_iii_2_1 : iiiRec (Cert.T1a.progs 12) b0 11 1 2 = true := by decide +kernel
theorem b0_iii_1_0 : iiiRec (Cert.T1a.progs 12) b0 12 0 1 = true := iiiRec_node _ _ _ _ _ b0_iii_2_0 b0_iii_2_1
theorem b0_ok : checkBox (Cert.T1a.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 4 where
  v0 := ![70021036700396, 41856189305540, 60904572288607, 40506989138113]
  sl := ![(-391505779119105), (-285337689049859), (-354293357699189), (-288037200554405)]
  r := ![36141857552, 38648258026, 36473997226, 36985330255]
  C := ![![(-46338461283916), (-211739209815712), (-85606539271874), (-591663572066248)],
    ![(-6409717666945), (-29288597772488), (-131713999558071), (-910332039263558)],
    ![(-30899551531786), (-365201444081983), (-90866458299904), (-628017132289263)],
    ![(-10094398110128), (-46125396057238), (-118015262862155), (-1067088622962434)]]
  y0 := 156932204079715
  hy := 34431348632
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
  v0 := ![69935724517259, 41794029803315, 60827376709916, 40444245559011]
  sl := ![(-391566631751975), (-285218491137756), (-354277538975161), (-287880173830793)]
  r := ![20226616512, 21640801985, 20414197131, 20691707566]
  C := ![![(-46266384309973), (-211642660038797), (-85526548715052), (-591967837182220)],
    ![(-6400392798473), (-29278193603516), (-131556181772996), (-910559698270692)],
    ![(-30852207837773), (-365165174454941), (-90764975079669), (-628225349871434)],
    ![(-10083021127132), (-46124144871066), (-117864181027449), (-1067241782077282)]]
  y0 := 156993534919465
  hy := 26899491118
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1a.progs 12) b2 11 0 2 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1a.progs 12) b2 11 1 2 = true := by decide +kernel
theorem b2_iii_1_0 : iiiRec (Cert.T1a.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1a.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 4 where
  v0 := ![69851521874306, 41732713643058, 60751200234444, 40382361082598]
  sl := ![(-391626589742973), (-285100935690669), (-354261994186026), (-287725334421392)]
  r := ![34266977413, 36647713602, 34578149535, 35061496600]
  C := ![![(-46195288708342), (-211547387800077), (-85447529119210), (-592268100188787)],
    ![(-6391187015577), (-29267896270188), (-131400411077887), (-910784344911268)],
    ![(-30805513809627), (-365129415639201), (-90664785119909), (-628430811171593)],
    ![(-10071784909492), (-46122880658661), (-117715089398591), (-1067392906565831)]]
  y0 := 157054058774480
  hy := 33624363897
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
  v0 := ![69768183660375, 41672061068742, 60675820547527, 40321153999284]
  sl := ![(-391685831234866), (-284984676969129), (-354246675492702), (-287572226144556)]
  r := ![19212317308, 20557060835, 19388005970, 19650566802]
  C := ![![(-46124965939497), (-211453114971036), (-85369252940589), (-592565236874075)],
    ![(-6382073618979), (-29257676818186), (-131246234218413), (-911006635170956)],
    ![(-30759332266277), (-365094062063565), (-90565597738036), (-628634116238892)],
    ![(-10060657016698), (-46121600775305), (-117567553061839), (-1067542438113699)]]
  y0 := 157113952172671
  hy := 26269034294
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_iii_2_0 : iiiRec (Cert.T1a.progs 12) b4 11 0 2 = true := by decide +kernel
theorem b4_iii_2_1 : iiiRec (Cert.T1a.progs 12) b4 11 1 2 = true := by decide +kernel
theorem b4_iii_1_0 : iiiRec (Cert.T1a.progs 12) b4 12 0 1 = true := iiiRec_node _ _ _ _ _ b4_iii_2_0 b4_iii_2_1
theorem b4_ok : checkBox (Cert.T1a.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 4 where
  v0 := ![69685929653410, 41612230799110, 60601435887536, 40260784199015]
  sl := ![(-391744203514883), (-284870018132054), (-354231620778642), (-287421247478674)]
  r := ![32492587355, 34754179185, 32784221178, 33241221838]
  C := ![![(-46055599916242), (-211360089393355), (-85291929023282), (-592858465316447)],
    ![(-6373076737385), (-29247563192620), (-131094057971234), (-911225984814064)],
    ![(-30713783775155), (-365059205525593), (-90467675450372), (-628834730817419)],
    ![(-10049667055444), (-46120309605673), (-117421960208238), (-1067689984089077)]]
  y0 := 157173057499832
  hy := 32836292867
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
  v0 := ![69604520401764, 41553047455986, 60527829173434, 40201074448636]
  sl := ![(-391801879955410), (-284756622044476), (-354216783765726), (-287271953740005)]
  r := ![18250299177, 19530481201, 18415433918, 18664586282]
  C := ![![(-45986987199213), (-211268039503096), (-85215334629720), (-593148640778815)],
    ![(-6364170271812), (-29237526923979), (-130943439512834), (-911443034325103)],
    ![(-30668734546507), (-365024743153152), (-90370734112443), (-629033240764681)],
    ![(-10038783286826), (-46119004378711), (-117277886129973), (-1067835975677446)]]
  y0 := 157231547146500
  hy := 25653353801
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1a.progs 12) b6 11 0 2 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1a.progs 12) b6 11 1 2 = true := by decide +kernel
theorem b6_iii_1_0 : iiiRec (Cert.T1a.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1a.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 4 where
  v0 := ![69524170583826, 41494665934551, 60455193985133, 40142180754798]
  sl := ![(-391858711820297), (-284644784483317), (-354202201197505), (-287124733599123)]
  r := ![30813188292, 32961827326, 31086611533, 31518816050]
  C := ![![(-45919307255183), (-211177207303589), (-85139674042363), (-593434999651282)],
    ![(-6355377797705), (-29227595425605), (-130794776204120), (-911657213210157)],
    ![(-30624302216718), (-364990764463911), (-90275030256098), (-629229124390247)],
    ![(-10028034658920), (-46117689499232), (-117135709908087), (-1067980029502246)]]
  y0 := 157289267192552
  hy := 32066692251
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
  v0 := ![69423716937151, 41421721272231, 60364404195053, 40068606073096]
  sl := ![(-391929631884721), (-284505080061631), (-354184055487819), (-286940860610818)]
  r := ![87964718522, 93879441442, 88750092317, 90190966410]
  C := ![![(-45834749186008), (-211063676149210), (-85044994969852), (-593792950441767)],
    ![(-6344382767734), (-29215142956744), (-130608909853531), (-911924916491597)],
    ![(-30568795477062), (-364948333220236), (-90155347329909), (-629473959144874)],
    ![(-10014587626379), (-46116008423304), (-116957992650543), (-1068160073577572)]]
  y0 := 157361417250116
  hy := 40083365313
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
  v0 := ![69324291803538, 41349571689936, 60274564699336, 39995844171197]
  sl := ![(-391999682098483), (-284366931721327), (-354166188770705), (-286759069002844)]
  r := ![29248825333, 31291490838, 29503964056, 29912836111]
  C := ![![(-45751117705182), (-210951337563962), (-84951189170190), (-594147175092683)],
    ![(-6333497452371), (-29202778556037), (-130424938957008), (-912189809229113)],
    ![(-30513903696947), (-364906389906345), (-90036853088922), (-629716222216110)],
    ![(-10001268389083), (-46114303864851), (-116782129945035), (-1068338217152898)]]
  y0 := 157432815744579
  hy := 31315129150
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

theorem cover (y x : ℝ) (h1 : ((156842682573271 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((157464130873729 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((156897772731083 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 156870227652177 27545078906 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((156966635428347 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 156932204079715 34431348632 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((157020434410583 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 156993534919465 26899491118 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((157087683138377 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 157054058774480 33624363897 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((157140221206965 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 157113952172671 26269034294 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((157205893792699 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 157173057499832 32836292867 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((157257200500301 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 157231547146500 25653353801 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((157321333884803 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 157289267192552 32066692251 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((157401500615429 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 157361417250116 40083365313 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 157432815744579 31315129150 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0200
#print axioms Run.R_T1a_0200.cover
