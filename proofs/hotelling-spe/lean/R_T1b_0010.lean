import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0010

def b0 : BoxData 5 where
  v0 := ![108769093933690, 76776216655638, 208616413216386, 99118162828341, 76205242547839]
  sl := ![(-303028960362108), (-372706759809582), (-498811637559691), (-345407035208898), (-376595513816139)]
  r := ![22619692, 31956863, 45212540, 23563035, 30719683]
  C := ![![436712760461893, (-283252995789560), 28142802848942, (-124807016852313), (-526130864336041)],
    ![55422569226102, (-35947217917434), 3571561402196, (-201986063997222), (-761353729087187)],
    ![47984438907499, (-31122827868493), 195730880245629, (-284700546481734), (-1482606886771293)],
    ![90252862380973, (-197308280451787), 19603704531845, (-139433437713842), (-562371836007931)],
    ![77449413521458, (-50233884576431), 4991023328916, (-192322969915270), (-988127233647875)]]
  y0 := 126543411487475
  hy := 363797865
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
  v0 := ![108768212703170, 76775132807732, 208614962645305, 99117158364229, 76204147390811]
  sl := ![(-303032480105550), (-372703672338902), (-498810639815253), (-345407629468841), (-376592704340151)]
  r := ![23945511, 32942518, 46718776, 24634695, 31756987]
  C := ![![436715715527822, (-283254083526378), 28141802879320, (-124806240948651), (-526132701273796)],
    ![55422901879158, (-35947328479305), 3571431767227, (-201984395030628), (-761358281338401)],
    ![47984926082684, (-31123052771765), 195732209829490, (-284700396750863), (-1482625111420707)],
    ![90253712058739, (-197308340651939), 19602938675924, (-139432408306541), (-562374014711212)],
    ![77450066240070, (-50234160924055), 4990854278015, (-192321178314650), (-988130386827185)]]
  y0 := 126544230032671
  hy := 454747331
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
  v0 := ![108767111150626, 76773778010477, 208613149435535, 99115902781660, 76202778456017]
  sl := ![(-303036879786105), (-372699813040560), (-498809392656031), (-345408372297739), (-376589192542229)]
  r := ![26014940, 34479275, 49067495, 26306808, 33374602]
  C := ![![436719409422007, (-283255443215826), 28140552879646, (-124805271016608), (-526134997255905)],
    ![55423317732652, (-35947466703234), 3571269720953, (-201982308800454), (-761363971643078)],
    ![47985535088117, (-31123333921252), 195733871838325, (-284700209561407), (-1482647892681747)],
    ![90254774231961, (-197308415949820), 19601981340936, (-139431121499821), (-562376737952059)],
    ![77450882199040, (-50234506393432), 4990642959931, (-192318938780606), (-988134328185397)]]
  y0 := 126545253214165
  hy := 568434163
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
  v0 := ![108765734187458, 76772084533637, 208610882929701, 99114333299653, 76201067305478]
  sl := ![(-303042379388755), (-372694988980148), (-498807833740323), (-345409300840068), (-376584802868361)]
  r := ![29245666, 36876200, 52731307, 28916477, 35898073]
  C := ![![436724026886261, (-283257142856422), 28138990321231, (-124804058519579), (-526137866936526)],
    ![55423837607599, (-35947639516878), 3571067159105, (-201979700978472), (-761371084509337)],
    ![47986296401864, (-31123685389981), 195735949394701, (-284699975534170), (-1482676369960070)],
    ![90256102067264, (-197308510146684), 19600784648627, (-139429512917055), (-562380141787091)],
    ![77451902242604, (-50234938284604), 4990378805362, (-192316139311068), (-988139254702025)]]
  y0 := 126546532191031
  hy := 710542703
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
  v0 := ![108764012948358, 76769967718415, 208608049807372, 99112371441213, 76198928395355]
  sl := ![(-303049253895122), (-372688959002308), (-498805885147751), (-345410461527681), (-376579315890923)]
  r := ![34290346, 40616232, 58448668, 32990431, 39836068]
  C := ![![436729798867389, (-283259267452140), 28137037031301, (-124802542770210), (-526141453573201)],
    ![55424487542030, (-35947855586636), 3570813950537, (-201976441147456), (-761379975569381)],
    ![47987248133040, (-31124124775686), 195738546411003, (-284699682936977), (-1482711967654969)],
    ![90257762046976, (-197308628009188), 19599288746405, (-139427502072407), (-562384396243336)],
    ![77453177445261, (-50235478233641), 4990048601266, (-192312639892927), (-988145412564782)]]
  y0 := 126548130912112
  hy := 888178378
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
  v0 := ![108761861344576, 76767321747550, 208604508420027, 99109919108894, 76196254801528]
  sl := ![(-303057847032847), (-372681421682622), (-498803449488387), (-345411912402362), (-376572457348653)]
  r := ![42168612, 46453651, 67373072, 39351486, 45983108]
  C := ![![436737014079431, (-283261923267050), 28134595275272, (-124800647883373), (-526145936143856)],
    ![55425300101853, (-35948125756176), 3570497430045, (-201972366275043), (-761391089358866)],
    ![47988437936054, (-31124674085618), 195741792792066, (-284699317091827), (-1482756466487796)],
    ![90259837311585, (-197308775519224), 19597418811068, (-139424988335059), (-562389713786219)],
    ![77454771680139, (-50236153302857), 4989635829133, (-192308265493350), (-988153109450987)]]
  y0 := 126550129313462
  hy := 1110222972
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
  v0 := ![108759171754055, 76764014359222, 208600081710164, 99106853679011, 76192912877720]
  sl := ![(-303068588462440), (-372672000271469), (-498800405041296), (-345413726019424), (-376563884451329)]
  r := ![54473600, 55566895, 81306742, 49285228, 55580497]
  C := ![![436746033462639, (-283265243145449), 28131542855832, (-124798278962140), (-526151538224008)],
    ![55426316023154, (-35948463596747), 3570101764140, (-201967272553845), (-761404981540187)],
    ![47989925407075, (-31125360844588), 195745850941351, (-284698859631254), (-1482812092707549)],
    ![90262431845412, (-197308960190981), 19595081301952, (-139421845879740), (-562396359890706)],
    ![77456764835532, (-50236997347049), 4989119837379, (-192302797295612), (-988162729867722)]]
  y0 := 126552627315149
  hy := 1387778715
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
  v0 := ![108755809631852, 76759880241390, 208594548360829, 99103021869023, 76188735579948]
  sl := ![(-303082015261012), (-372660223880115), (-498796599681059), (-345415993077826), (-376553168767991)]
  r := ![73694545, 69796988, 103065446, 64800198, 70567495]
  C := ![![436757308266841, (-283269393164905), 28127726980891, (-124795317322048), (-526158539053500)],
    ![55427586270880, (-35948886098444), 3569607157860, (-201960905198196), (-761422346680131)],
    ![47991785085292, (-31126219483213), 195750923898225, (-284698287564735), (-1482881629668220)],
    ![90265675720590, (-197309191474732), 19592159275008, (-139417917367453), (-562404666233586)],
    ![77459256845049, (-50238052726747), 4988474806125, (-192295961738679), (-988174754308871)]]
  y0 := 126555749817257
  hy := 1734723393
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
  v0 := ![108751606769640, 76754712777810, 208587631733525, 99098232071173, 76183514124896]
  sl := ![(-303098798777250), (-372645503973093), (-498791843291136), (-345418826958809), (-376539774848716)]
  r := ![103721285, 92020792, 137049567, 89035013, 93974453]
  C := ![![436771402670735, (-283274580957041), 28122956589328, (-124791614508614), (-526167287323407)],
    ![55429174621255, (-35949414539550), 3568988862650, (-201952945684711), (-761444052969710)],
    ![47994110213411, (-31127293078203), 195757265516652, (-284697572105395), (-1482968557410590)],
    ![90269731670607, (-197309481273202), 19588506521701, (-139413006034772), (-562415047150025)],
    ![77462372740134, (-50239372458278), 4987668452093, (-192287416808575), (-988189783173073)]]
  y0 := 126559652944891
  hy := 2168404241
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
  v0 := ![108747447458135, 76749599342910, 208580787219348, 99093492128366, 76178347242833]
  sl := ![(-303115407484818), (-372630938035220), (-498787136786457), (-345421631383682), (-376526521198615)]
  r := ![71263208, 68027112, 100359227, 62847436, 68696947]
  C := ![![436785351240743, (-283279715002503), 28118235290039, (-124787949431281), (-526175941438674)],
    ![55430747017683, (-35949937819436), 3568376967127, (-201945068734068), (-761465533004226)],
    ![47996411701509, (-31128355814415), 195763541538559, (-284696863687360), (-1483054586812019)],
    ![90273746580893, (-197309768811735), 19584891577650, (-139408145104637), (-562425317730886)],
    ![77465457143947, (-50240678996995), 4986870426484, (-192278960358902), (-988204653640975)]]
  y0 := 126563515414945
  hy := 1694065813
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((126543047689610 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((126565209480758 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((126543775285340 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 126543411487475 363797865 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((126544684780002 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 126544230032671 454747331 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((126545821648328 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 126545253214165 568434163 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((126547242733734 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 126546532191031 710542703 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((126549019090490 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 126548130912112 888178378 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((126551239536434 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 126550129313462 1110222972 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((126554015093864 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 126552627315149 1387778715 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((126557484540650 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 126555749817257 1734723393 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((126561821349132 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 126559652944891 2168404241 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 126563515414945 1694065813 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0010
#print axioms Run.R_T1b_0010.cover
