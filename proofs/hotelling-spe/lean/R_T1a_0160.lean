import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0160

def b0 : BoxData 4 where
  v0 := ![73856678938401, 44688479616752, 64391900314331, 43374381516605]
  sl := ![(-388661128699648), (-290799536137051), (-355079996602636), (-295256608975184)]
  r := ![20009099755, 21372565606, 20252920763, 20526765062]
  C := ![![(-49626182985147), (-216103678990916), (-89128878370771), (-577933616593575)],
    ![(-6826289754039), (-29725968046894), (-138803773629885), (-900037881740728)],
    ![(-33065127622090), (-366875326719700), (-95400451496153), (-618600042608782)],
    ![(-10598060532242), (-46150635277982), (-124835033801401), (-1060152756378226)]]
  y0 := 154164608994480
  hy := 27664522033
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
  v0 := ![73770723387180, 44624186207275, 64313380316037, 43309106966168]
  sl := ![(-388727205366349), (-290674820022918), (-355060676808215), (-295091266946773)]
  r := ![33803855618, 36088709572, 34207625035, 34680924923]
  C := ![![(-49551478491696), (-216005354511705), (-89051550824798), (-578242435237408)],
    ![(-6817019212479), (-29716825744189), (-138645017076785), (-900269917429522)],
    ![(-33015777956615), (-366836846672016), (-95299476035589), (-618812368670422)],
    ![(-10586946921527), (-46150736417771), (-124681614174908), (-1060309357210889)]]
  y0 := 154226854169054
  hy := 34580652541
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1a.progs 12) b1 11 0 2 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1a.progs 12) b1 11 1 2 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T1a.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1a.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 4 where
  v0 := ![73685648831986, 44560589661238, 64235682431839, 43244548337977]
  sl := ![(-388792499682511), (-290551491997246), (-355041634700029), (-294927786366528)]
  r := ![19007537560, 20305926877, 19237109443, 19497168590]
  C := ![![(-49477586863227), (-215908061782631), (-88974942398191), (-578548034815548)],
    ![(-6807840455179), (-29707747099032), (-138487882100774), (-900499510037328)],
    ![(-32966972315211), (-366798806710770), (-95199506398794), (-619022455737520)],
    ![(-10575939184898), (-46150806369243), (-124529794075236), (-1060464295584501)]]
  y0 := 154288450956392
  hy := 27016134797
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
  v0 := ![73601679680836, 44497856360723, 64159010965365, 43180874223132]
  sl := ![(-388856843072482), (-290429873188207), (-355022917503957), (-294766592222694)]
  r := ![32056986405, 34228051313, 32436284216, 32883983101]
  C := ![![(-49404701310731), (-215812056562612), (-88899257786802), (-578849611280724)],
    ![(-6798777826996), (-29698757122888), (-138332783387228), (-900726056488693)],
    ![(-32918838020422), (-366761305448184), (-95100807346312), (-619229752141624)],
    ![(-10565066651551), (-46150845998474), (-124379973002397), (-1060617165122210)]]
  y0 := 154349237259685
  hy := 33770168496
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1a.progs 12) b3 11 0 2 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1a.progs 12) b3 11 1 2 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T1a.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1a.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 4 where
  v0 := ![73496698717710, 44419476654149, 64063177303415, 43101330508624]
  sl := ![(-388937143980386), (-290277970066658), (-354999624603592), (-294565288188877)]
  r := ![72635716915, 77461665603, 73485468395, 74634603032]
  C := ![![(-49313641588049), (-215692060280999), (-88804534481134), (-579226579102393)],
    ![(-6787443086492), (-29687476653931), (-138138866323192), (-901009204642181)],
    ![(-32858710813926), (-366714482035170), (-94977371027088), (-619488836168006)],
    ![(-10551462543297), (-46150854442131), (-124192698643031), (-1060808210274843)]]
  y0 := 154425220138801
  hy := 42212710620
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
  v0 := ![73392789985776, 44341953752321, 63968348083531, 43022668841848]
  sl := ![(-389016467930798), (-290127780466830), (-354976687325069), (-294366286871403)]
  r := ![30430042698, 32495713138, 30785785917, 31209867760]
  C := ![![(-49223582024728), (-215573325151130), (-88710669387059), (-579599617304094)],
    ![(-6776219393027), (-29676266667765), (-137946921525163), (-901289365492332)],
    ![(-32799254312865), (-366668204332691), (-94855152237153), (-619745181902502)],
    ![(-10537985463697), (-46150817826754), (-124007377265866), (-1060997220129409)]]
  y0 := 154500411529592
  hy := 32978680171
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1a.progs 12) b5 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1a.progs 12) b5 11 0 2 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1a.progs 12) b5 11 1 2 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T1a.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1a.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 4 where
  v0 := ![73290227718462, 44265490204081, 63874772608904, 42945094285803]
  sl := ![(-389094611011214), (-289979694489043), (-354954161702976), (-294170104128782)]
  r := ![68032863235, 72564712340, 68817509091, 69887791818]
  C := ![![(-49134757769392), (-215456163224897), (-88617914136187), (-579967744459507)],
    ![(-6765136569835), (-29665158335980), (-137757455863261), (-901565803464005)],
    ![(-32740623315474), (-366622591885416), (-94734475120092), (-619998116560491)],
    ![(-10524671419852), (-46150737813074), (-123824496522067), (-1061183699347824)]]
  y0 := 154574613559976
  hy := 41223350213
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
  v0 := ![73188713546457, 44189861565236, 63782177710492, 42868378684629]
  sl := ![(-389171805875171), (-289833275216083), (-354931977820705), (-293976160129072)]
  r := ![28887906787, 30853447720, 29221670748, 29623476326]
  C := ![![(-49046907942720), (-215340232381068), (-88526002706771), (-580332034512842)],
    ![(-6754162571311), (-29654120894721), (-137569918440297), (-901839326470765)],
    ![(-32682645189629), (-366577509476619), (-94614990156478), (-620248379617865)],
    ![(-10511482107674), (-46150615699962), (-123643522971417), (-1061368193816873)]]
  y0 := 154648042652542
  hy := 32205742353
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T1a.progs 12) b7 = true := by decide +kernel
theorem b7_iii_2_0 : iiiRec (Cert.T1a.progs 12) b7 11 0 2 = true := by decide +kernel
theorem b7_iii_2_1 : iiiRec (Cert.T1a.progs 12) b7 11 1 2 = true := by decide +kernel
theorem b7_iii_1_0 : iiiRec (Cert.T1a.progs 12) b7 12 0 1 = true := iiiRec_node _ _ _ _ _ b7_iii_2_0 b7_iii_2_1
theorem b7_ok : checkBox (Cert.T1a.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 4 where
  v0 := ![73088515361879, 44115265470650, 63690806825983, 42792722075173]
  sl := ![(-389247854000787), (-289688903111905), (-354910189962063), (-293784957838077)]
  r := ![63753181030, 68009027470, 64477770676, 65474323358]
  C := ![![(-48960261967088), (-215225837313049), (-88435181367681), (-580691529032651)],
    ![(-6743326547009), (-29643184983998), (-137384804440401), (-902109216293229)],
    ![(-32625470930246), (-366533073628324), (-94497014168867), (-620495314173607)],
    ![(-10498452750235), (-46150453303941), (-123464932820932), (-1061550219941830)]]
  y0 := 154720505572836
  hy := 40257177941
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1a.progs 12) b8 11 0 2 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1a.progs 12) b8 11 1 2 = true := by decide +kernel
theorem b8_iii_1_0 : iiiRec (Cert.T1a.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1a.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 4 where
  v0 := ![72989341651791, 44041482992124, 63600393230268, 42717901988405]
  sl := ![(-389322981723234), (-289546152369001), (-354888730587924), (-293595932355178)]
  r := ![27426359756, 29296881918, 27739621795, 28120478357]
  C := ![![(-48874565403267), (-215112643990220), (-88345189521305), (-581047276759220)],
    ![(-6732597155023), (-29632320266959), (-137201575573244), (-902376261637681)],
    ![(-32568932238862), (-366489152674970), (-94380205392527), (-620739642084061)],
    ![(-10485545847652), (-46150251615708), (-123288205142359), (-1061730310486764)]]
  y0 := 154792213671043
  hy := 31450920266
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((154136944472447 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((154823664591309 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((154192273516513 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 154164608994480 27664522033 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((154261434821595 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 154226854169054 34580652541 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((154315467091189 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 154288450956392 27016134797 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((154383007428181 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 154349237259685 33770168496 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((154467432849421 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 154425220138801 42212710620 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((154533390209763 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 154500411529592 32978680171 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((154615836910189 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 154574613559976 41223350213 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((154680248394895 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 154648042652542 32205742353 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((154760762750777 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 154720505572836 40257177941 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 154792213671043 31450920266 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0160
#print axioms Run.R_T1a_0160.cover
