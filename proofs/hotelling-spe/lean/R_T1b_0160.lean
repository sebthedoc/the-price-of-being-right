import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0160

def b0 : BoxData 5 where
  v0 := ![97588175514559, 64518675905668, 191587099766422, 87068179305789, 63751751774519]
  sl := ![(-344509388444209), (-338020918591284), (-488069771619493), (-352756817423542), (-345635583422143)]
  r := ![21187814167, 16288038681, 27193705402, 17002110972, 16822031725]
  C := ![![474510757269959, (-296760821415970), 14363644116479, (-113133604002377), (-537605020812235)],
    ![61018421740159, (-38161151627620), 1847053793822, (-181303971341115), (-815483428799658)],
    ![55480709822398, (-34697845659733), 213151945020899, (-281876061933589), (-1725356856123847)],
    ![103998273079604, (-200218836801973), 9690875310012, (-125103486602827), (-581012129911480)],
    ![88031880992148, (-55055471164292), 2664762790101, (-169599311491865), (-1019396981456136)]]
  y0 := 136261138150470
  hy := 27664521908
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
  v0 := ![97511962139432, 64443949424612, 191479175193541, 86990165493479, 63675338412972]
  sl := ![(-344769985960722), (-337810919197500), (-488008050717640), (-352805865992262), (-345452533062881)]
  r := ![35736496707, 27467169193, 45973913092, 28677421458, 28386100396]
  C := ![![474767674421824, (-296848920040489), 14263152009771, (-113044164580335), (-537607032769373)],
    ![61063459456540, (-38179983537600), 1834491797555, (-181167361990517), (-815835011213096)],
    ![55538951195060, (-34725779724815), 213275550032344, (-281852965210551), (-1727111466276149)],
    ![104108900687766, (-200250354078608), 9621733640952, (-124999862933395), (-581083128404536)],
    ![88116505928951, (-55094925438226), 2647229763832, (-169445721077880), (-1019555099935433)]]
  y0 := 136323383324763
  hy := 34580652385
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
  v0 := ![97416614401400, 64350606601984, 191344288655523, 86892632971669, 63579878601620]
  sl := ![(-345095571784619), (-337548623880544), (-487931021308409), (-352867203311618), (-345223982791141)]
  r := ![80891430397, 61906507853, 104651995177, 64886581592, 64229958653]
  C := ![![475089032993175, (-296959028834159), 14137323243951, (-112932126854245), (-537608189594699)],
    ![61119895331236, (-38203586063983), 1818757447399, (-180996552192024), (-816274668957806)],
    ![55611919905507, (-34760772360282), 213430303847583, (-281824038785217), (-1729308931408964)],
    ![104247570939265, (-200289957487009), 9535200470676, (-124870152816222), (-581170980238668)],
    ![88222561320284, (-55144371499963), 2625257120621, (-169253612553077), (-1019751947272069)]]
  y0 := 136401189792629
  hy := 43225815481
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
  v0 := ![97322171294976, 64258307445654, 191210828128605, 86796099718575, 63485475317010]
  sl := ![(-345417587903092), (-337289283421889), (-487854927194059), (-352927930357141), (-344998100147335)]
  r := ![33905926033, 26080241161, 43706949030, 27208162143, 26939840372]
  C := ![![475407274733458, (-297067973742367), 14012571760644, (-112820996012544), (-537607847231156)],
    ![61175894452171, (-38227010760347), 1803152068957, (-180827469652145), (-816709946159994)],
    ![55684310768878, (-34795482207598), 213583717363843, (-281795353838245), (-1731488120671416)],
    ![104385218176302, (-200329373991145), 9449452572933, (-124741597128063), (-581256935959792)],
    ![88327811216786, (-55193442123872), 2603451522339, (-169063373896929), (-1019945867089699)]]
  y0 := 136478185776454
  hy := 33770168344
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
  v0 := ![97228884529912, 64167292269718, 191079144049824, 86700820350990, 63392374717827]
  sl := ![(-345735191108709), (-337033571976852), (-487779963686413), (-352987885837158), (-344775468985418)]
  r := ![75694323751, 57991949822, 98128469910, 60721481292, 60131078651]
  C := ![![475721552588662, (-297175467551740), 13889234347741, (-112711074359355), (-537606057428638)],
    ![61231303470892, (-38250193077753), 1787717875503, (-180660561797154), (-817139693067612)],
    ![55755926414988, (-34829814648910), 213735378253983, (-281766988896022), (-1733643154886795)],
    ![104521464809588, (-200368491292034), 9364719619643, (-124614541894826), (-581340803360179)],
    ![88431967355542, (-55242002600893), 2581872340552, (-168875510942656), (-1020136378853305)]]
  y0 := 136554168655228
  hy := 42212710430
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
  v0 := ![97136485124700, 64077293093498, 190948851584233, 86606517540570, 63300303042472]
  sl := ![(-346049311944941), (-336780735599547), (-487705907320997), (-353047243185112), (-344555429634880)]
  r := ![32171869645, 24765178997, 41553696120, 25816475510, 25569355993]
  C := ![![476032773898081, (-297281823331955), 13766959573825, (-112602050901891), (-537602864804558)],
    ![61286278174603, (-38273197813217), 1772410977402, (-180495344201118), (-817565158801158)],
    ![55826969022942, (-34863866633246), 213885720400571, (-281738864160337), (-1735780177454220)],
    ![104656693219573, (-200407415123822), 9280758410929, (-124488624056688), (-581422860343516)],
    ![88535322512609, (-55290189140351), 2560458591760, (-168689480822198), (-1020324067413124)]]
  y0 := 136629360045681
  hy := 32978680023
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
  v0 := ![97045219260525, 63988544303580, 190820292871109, 86513440008492, 63209500426202]
  sl := ![(-346359127958394), (-336531431751284), (-487632948291831), (-353105844811758), (-344338551093219)]
  r := ![70870706602, 54353721031, 92058315218, 56855405822, 56324272480]
  C := ![![476340110650676, (-297386760806251), 13646077299761, (-112494221885017), (-537598326425040)],
    ![61340668246958, (-38295961704202), 1757272759108, (-180332253946556), (-817985219403222)],
    ![55897245126585, (-34897545460703), 214034339878936, (-281711056462809), (-1737893425349491)],
    ![104790532936369, (-200446034935325), 9197793740859, (-124364182269397), (-581502923453187)],
    ![88637593997529, (-55337869675887), 2539268544282, (-168505778000172), (-1020508467358813)]]
  y0 := 136703562075732
  hy := 41223350028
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
  v0 := ![96954823703077, 63900784651732, 190693092229416, 86421316822918, 63119699919553]
  sl := ![(-346665546952428), (-336284925586915), (-487560869220047), (-353163860297443), (-344124190977274)]
  r := ![30529115227, 23518187992, 39508409713, 24498160097, 24270590596]
  C := ![![476644450492675, (-297490585705415), 13526242854590, (-112387281918860), (-537592476746477)],
    ![61394626830132, (-38318548502941), 1742260151383, (-180170817575191), (-818401095724534)],
    ![55966953345078, (-34930946355434), 214181662016049, (-281683487417331), (-1739988925214000)],
    ![104923360056561, (-200484455449339), 9115587394296, (-124240860679022), (-581581258018238)],
    ![88739069660974, (-55385178157660), 2518242278252, (-168323871456965), (-1020690144465014)]]
  y0 := 136776991167969
  hy := 32205742209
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
  v0 := ![96865539216933, 63814242749921, 190567583699234, 86330390944261, 63031135787682]
  sl := ![(-346967766710065), (-336041858309873), (-487489855329232), (-353221135677134), (-343912903834708)]
  r := ![66390815716, 50970214788, 86406668325, 53264550077, 52786497806]
  C := ![![476944984056133, (-297593024523782), 13407779287166, (-112281521279178), (-537585377730193)],
    ![61448006598405, (-38340896216291), 1727413722021, (-180011462058172), (-818811689031653)],
    ![56035904060918, (-34963978506692), 214327291143990, (-281656232187846), (-1742061028326140)],
    ![105054811145768, (-200522567865954), 9034359378365, (-124118990705367), (-581657688933837)],
    ![88839472313600, (-55431985127638), 2497436971952, (-168144244529424), (-1020868647919576)]]
  y0 := 136849454087939
  hy := 40257177761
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
  v0 := ![96777108206640, 63728663902772, 190443400532157, 86240397691928, 62943547714150]
  sl := ![(-347266672843292), (-335801513656009), (-487419695141563), (-353277836753687), (-343704064074901)]
  r := ![28971981573, 22334478265, 37563757507, 23248416083, 23038588176]
  C := ![![477242579663244, (-297694375809727), 13290348599613, (-112176640134842), (-537577054305805)],
    ![61500958055053, (-38363067546945), 1712691211121, (-179853724674857), (-819218192557377)],
    ![56104292356197, (-34996735423335), 214471644172617, (-281629213801131), (-1744115646286542)],
    ![105185256033218, (-200560475843839), 8953876377472, (-123998223602994), (-581732469519820)],
    ![88939084896419, (-55478422277430), 2476793758089, (-167966377817448), (-1021044525100627)]]
  y0 := 136921162185825
  hy := 31450920125
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((136233473628562 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((136952613105950 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((136288802672378 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 136261138150470 27664521908 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((136357963977148 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 136323383324763 34580652385 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((136444415608110 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 136401189792629 43225815481 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((136511955944798 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 136478185776454 33770168344 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((136596381365658 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 136554168655228 42212710430 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((136662338725704 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 136629360045681 32978680023 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((136744785425760 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 136703562075732 41223350028 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((136809196910178 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 136776991167969 32205742209 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((136889711265700 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 136849454087939 40257177761 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 136921162185825 31450920125 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0160
#print axioms Run.R_T1b_0160.cover
