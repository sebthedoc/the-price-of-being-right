import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0110

def b0 : BoxData 5 where
  v0 := ![101919650473996, 68944464928183, 197886305719726, 91585668501773, 68265682785842]
  sl := ![(-329196883174131), (-350488100603800), (-491810924830590), (-349944405837723), (-356606824050811)]
  r := ![26002126831, 19698661605, 31852667443, 20895054231, 20524077037]
  C := ![![459858050271491, (-291641237471113), 19941617749818, (-118030400389554), (-535861062436249)],
    ![58581493034438, (-37152288866928), 2540370317790, (-189176116014877), (-795213237984421)],
    ![52306401990763, (-33172636197717), 206250843318138, (-283134404539157), (-1628154572152552)],
    ![98046458774365, (-198650361406740), 13583159937828, (-130893256948829), (-575801144274240)],
    ![83459959418468, (-52930172321047), 3619218163422, (-178371483073728), (-1009246269908139)]]
  y0 := 132642003227487
  hy := 31282546797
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
  v0 := ![101837293852089, 68856852690449, 197763332772776, 91498154548415, 68176537024735]
  sl := ![(-329497079694889), (-350240687767804), (-491735254791251), (-349998269729854), (-356387199048628)]
  r := ![44058061683, 33364351962, 54088212555, 35401423246, 34785454860]
  C := ![![460137217509303, (-291740389659797), 19838156398910, (-117941063449835), (-535924838790414)],
    ![58625262659230, (-37170123000898), 2527544144019, (-189024559693378), (-795605040620727)],
    ![52364024002215, (-33200315439062), 206379985301753, (-283111808745500), (-1629960136272019)],
    ![98153047659450, (-198675715832110), 13509819219543, (-130785328573995), (-575922544283586)],
    ![83542110971816, (-52968130115288), 3601798333821, (-178204038072464), (-1009461239153525)]]
  y0 := 132712388957780
  hy := 39103183496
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
  v0 := ![101755721222178, 68770213960466, 197641659407174, 91411538934906, 68088373898968]
  sl := ![(-329794077199922), (-349996049693214), (-491660488121393), (-350051607438319), (-356170109083680)]
  r := ![24689926537, 18716065890, 30295316617, 19839278226, 19492667888]
  C := ![![460413719895186, (-291838538647167), 19735575249345, (-117852419315776), (-535986810222119)],
    ![58668726061977, (-37187847664739), 2514827443116, (-188874513649855), (-795992827843230)],
    ![52421211412132, (-33227788555288), 206507970200522, (-283089364409594), (-1631750012636076)],
    ![98258889890195, (-198701014687797), 13437152083033, (-130678332101932), (-576041906213790)],
    ![83623679452673, (-53005832261738), 3584518330255, (-178038206577863), (-1009673298015420)]]
  y0 := 132782041503382
  hy := 30549362106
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
  v0 := ![101675149875564, 68684774537649, 197521605131013, 91326050057003, 68001423449271]
  sl := ![(-330087095481199), (-349754822965716), (-491586817453905), (-350104277292052), (-355956116581006)]
  r := ![41760729962, 31644058816, 51350614046, 33553273471, 32978682608]
  C := ![![460686820263456, (-291935424325848), 19634151284257, (-117764710081021), (-536046852367520)],
    ![58711763101238, (-37205413135276), 2502254434446, (-188726375640532), (-796375578400907)],
    ![52477807593247, (-33254980072283), 206634455109098, (-283067134162835), (-1633519391535022)],
    ![98363693757422, (-198726183602245), 13365352841300, (-130572556475345), (-576158942678287)],
    ![83704440090315, (-53043174149738), 3567424913431, (-177874430040129), (-1009881911307270)]]
  y0 := 132850777568120
  hy := 38186702632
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
  v0 := ![101595347381617, 68600283076254, 197402819117150, 91241439022542, 67915430148057]
  sl := ![(-330376990558718), (-349516296972511), (-491514023883977), (-350156431629693), (-355744588725815)]
  r := ![23445942173, 17783904721, 28815730112, 18838559323, 18514684346]
  C := ![![460957305877228, (-292031327533226), 19533595563753, (-117677688537132), (-536105178308712)],
    ![58754493684659, (-37222867650662), 2489789189923, (-188579716408859), (-796754407841591)],
    ![52533971629104, (-33281966203452), 206759802948484, (-283045056630142), (-1635273335847718)],
    ![98467752062667, (-198751288377825), 13294215102678, (-130467700368056), (-576274021208291)],
    ![83784618560784, (-53080259436625), 3550469495901, (-177712235699142), (-1010087709891261)]]
  y0 := 132918797632183
  hy := 29833361431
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
  v0 := ![101516526250649, 68516959831210, 197285613309670, 91157928931568, 67830618422623]
  sl := ![(-330663000946238), (-349281092564326), (-491442295043835), (-350207931952516), (-355536073721950)]
  r := ![39587574261, 30015518596, 48755418013, 31805267207, 31269147580]
  C := ![![461224455927555, (-292125994224769), 19434179413777, (-117591592062942), (-536161671632073)],
    ![58796799909595, (-37240162376653), 2477465242169, (-188434924619814), (-797128318394116)],
    ![52589549894446, (-33308672927702), 206883677992232, (-283023193259868), (-1637007134151398)],
    ![98570778431898, (-198776255553706), 13223929023780, (-130364046695396), (-576386864507686)],
    ![83863994262982, (-53116985426250), 3533697942329, (-177552055159302), (-1010290174070185)]]
  y0 := 132985922695402
  hy := 37291701788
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
  v0 := ![101417903935189, 68412884616823, 197139130084326, 91053524040607, 67724673648217]
  sl := ![(-331020414077831), (-348987342489813), (-491352783265356), (-350272352245729), (-355275750487959)]
  r := ![113755053722, 85411983728, 140769685473, 91240006793, 89543497901]
  C := ![![461558704319758, (-292244361940722), 19309652935944, (-117483664810317), (-536230798157407)],
    ![58849874640487, (-37261877857872), 2462028435378, (-188253848549008), (-797595800601196)],
    ![52659236376186, (-33342161660075), 207038769150042, (-282995758267440), (-1639178493252698)],
    ![98700032041527, (-198807733144714), 13135953427854, (-130234232807704), (-576526910570207)],
    ![83963565527619, (-53163072008469), 3512678440313, (-177351661992421), (-1010542377902727)]]
  y0 := 133069829024425
  hy := 46614627235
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
  v0 := ![101320204067752, 68309979679962, 196994198969316, 90950187788979, 67619908806141]
  sl := ![(-331373992966293), (-348696931328762), (-491264367068680), (-350336150435450), (-355018489300481)]
  r := ![37561920506, 28500587891, 46353181245, 30175603698, 29677136566]
  C := ![![461889809390993, (-292361532961794), 19186143386176, (-117376527072512), (-536297572190727)],
    ![58902605684798, (-37283472688340), 2446717410756, (-188074565039241), (-798058518651627)],
    ![52728430177985, (-33375416309423), 207192516236266, (-282968494350048), (-1641331748681572)],
    ![98828453506917, (-198839175956726), 13048765006966, (-130105502147308), (-576664394241597)],
    ![84062483411398, (-53208873664341), 3491817371454, (-177153173760079), (-1010790994637689)]]
  y0 := 133152861329186
  hy := 36417677526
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
  v0 := ![101223687488322, 68208512700681, 196851200388792, 90848192767906, 67516596797142]
  sl := ![(-331722809010962), (-348410613069139), (-491177273250647), (-350399156728193), (-354764954533113)]
  r := ![84575396621, 63868036753, 104860869320, 67896433905, 66755916482]
  C := ![![462216886245359, (-292477196340502), 19063985802758, (-117270473338607), (-536361873062235)],
    ![58954846080361, (-37304885661656), 2431573536418, (-187897550009944), (-798515253868492)],
    ![52796940485535, (-33408344844348), 207344506011704, (-282941478341221), (-1643461093075204)],
    ![98955686145987, (-198870490161204), 12962597592077, (-129978203960242), (-576798991707663)],
    ![84160473216164, (-53254262190428), 3471171465801, (-176957119979352), (-1011035402495381)]]
  y0 := 133234801103619
  hy := 45522096907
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
  v0 := ![101128076343559, 68108184682622, 196709716313334, 90747242132193, 67414433563601]
  sl := ![(-332067881504530), (-348127542599998), (-491091242038202), (-350461553028160), (-354514394357949)]
  r := ![35623172073, 27039648295, 44033166341, 28612668648, 28144654435]
  C := ![![462540875655282, (-292591686941991), 18942833688109, (-117165206529726), (-536423942308384)],
    ![59006740213899, (-37326174980045), 2416553704072, (-187722291160157), (-798967337307575)],
    ![52864958605628, (-33441038906293), 207495173287158, (-282914636374700), (-1645572598397438)],
    ![99082082754601, (-198901756280670), 12877204164192, (-129851977168017), (-576931132757000)],
    ![84257806706431, (-53299362499240), 3450682314517, (-176762935815827), (-1011276346169364)]]
  y0 := 133315887338734
  hy := 35564138208
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((132610720680690 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((133351451476942 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((132673285774284 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 132642003227487 31282546797 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((132751492141276 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 132712388957780 39103183496 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((132812590865488 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 132782041503382 30549362106 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((132888964270752 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 132850777568120 38186702632 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((132948630993614 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 132918797632183 29833361431 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((133023214397190 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 132985922695402 37291701788 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((133116443651660 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 133069829024425 46614627235 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((133189279006712 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 133152861329186 36417677526 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((133280323200526 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 133234801103619 45522096907 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 133315887338734 35564138208 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0110
#print axioms Run.R_T1b_0110.cover
