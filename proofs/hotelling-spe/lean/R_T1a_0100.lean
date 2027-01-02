import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0100

def b0 : BoxData 4 where
  v0 := ![79761847909906, 49200858669234, 69831033414788, 47976999852892]
  sl := ![(-383866212127849), (-299657034608228), (-356615134377417), (-307048015820870)]
  r := ![31539061397, 33573152858, 32064360800, 32491995447]
  C := ![![(-54876754879196), (-222919815870532), (-94258776305607), (-556575413242745)],
    ![(-7454144979535), (-30280154684223), (-149696478675951), (-883921717908988)],
    ![(-36553866008044), (-369638904886141), (-102263476725424), (-603841244804140)],
    ![(-11341326441827), (-46070625125432), (-135442236203741), (-1049234744189156)]]
  y0 := 149861853494529
  hy := 35221016688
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
  v0 := ![79653760099698, 49116515957419, 69730635460319, 47890584191733]
  sl := ![(-383958500491269), (-299489378520108), (-356583102479705), (-306824048101334)]
  r := ![69371219068, 73769336456, 70514963985, 71581747197]
  C := ![![(-54778485494056), (-222793913301566), (-94168183226662), (-556969075594108)],
    ![(-7442831667956), (-30271329672462), (-149497353753209), (-884220126911352)],
    ![(-36488164594690), (-369586030673265), (-102139228006365), (-604114781185395)],
    ![(-11328090601570), (-46073373745107), (-135246869459555), (-1049437771657363)]]
  y0 := 149941100782077
  hy := 44026270860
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
  v0 := ![79546772645782, 49033098257987, 69631292175376, 47805130731516]
  sl := ![(-384049683282039), (-299323647149337), (-356551550330971), (-306602677116357)]
  r := ![29941026967, 31877359235, 30434993765, 30840549741]
  C := ![![(-54681298519536), (-222669336553910), (-94078388382497), (-557358622841902)],
    ![(-7431626332105), (-30262545873799), (-149300246242889), (-884515360717800)],
    ![(-36423203586927), (-369533785114735), (-102016191431850), (-604385395430630)],
    ![(-11314975661317), (-46076047786775), (-135053536857685), (-1049638601866623)]]
  y0 := 150019522577046
  hy := 34395524109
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
  v0 := ![79441168035714, 48950823403034, 69533264637304, 47720862087757]
  sl := ![(-384139525490346), (-299160269694338), (-356520555399271), (-306384475388887)]
  r := ![65045440738, 69181350206, 66106148323, 67101528742]
  C := ![![(-54585447576746), (-222546412895712), (-93989633313029), (-557743030586547)],
    ![(-7420558839046), (-30253828165270), (-149105676946395), (-884806645226191)],
    ![(-36359151804554), (-369482302659819), (-101894693831786), (-604652378514502)],
    ![(-11302016740921), (-46078641759652), (-134862747268717), (-1049836709836446)]]
  y0 := 150096912506291
  hy := 42994405136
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
  v0 := ![79336639175506, 48869449775025, 69436266589688, 47637530267382]
  sl := ![(-384228294000849), (-298998762882107), (-356490021858534), (-306168796717145)]
  r := ![28426192532, 30269572325, 28890834521, 29275526111]
  C := ![![(-54490651015814), (-222424783250074), (-93901664268681), (-558123420715543)],
    ![(-7409597278561), (-30245152846052), (-148913080417383), (-885094832760692)],
    ![(-36295820353645), (-369431430192968), (-101774383813996), (-604916512160580)],
    ![(-11289176637273), (-46081164746748), (-134673944317804), (-1050032676795338)]]
  y0 := 150173496290439
  hy := 33589379012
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
  v0 := ![79233462035619, 48789189909844, 69340552958326, 47555352414304]
  sl := ![(-384315759941493), (-298839545175747), (-356460024791572), (-305956199177206)]
  r := ![61019680127, 64910827851, 62004137886, 62933476630]
  C := ![![(-54397156272513), (-222304767162744), (-93814717732264), (-558498792872466)],
    ![(-7398770856352), (-30236544430228), (-148722965480150), (-885379167585677)],
    ![(-36233373879668), (-369381298719672), (-101655580877153), (-605177104200932)],
    ![(-11276489718867), (-46083611591891), (-134487624943755), (-1050225990339084)]]
  y0 := 150249072393216
  hy := 41986723765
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
  v0 := ![79131336556209, 48709808147951, 69245844255244, 47474086742564]
  sl := ![(-384402183054736), (-298682145806250), (-356430471570304), (-305746053431631)]
  r := ![26990162208, 28743525988, 27426561115, 27790844165]
  C := ![![(-54304688671878), (-222186014069313), (-93728544982555), (-558870242538505)],
    ![(-7388048345953), (-30227979459696), (-148534779576782), (-885660481584663)],
    ![(-36171628281719), (-369331759229512), (-101537941336406), (-605434917528057)],
    ![(-11263919548388), (-46085990887005), (-134303245798764), (-1050417217497766)]]
  y0 := 150323861244922
  hy := 32802127941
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
  v0 := ![79030532338354, 48631511862202, 69152389400566, 47393945064813]
  sl := ![(-384487340434081), (-298526972787486), (-356401434976737), (-305538903499393)]
  r := ![45972849238, 48949272663, 46709064758, 47354335841]
  C := ![![(-54213489620633), (-222068835976589), (-93643377535321), (-559236792834374)],
    ![(-7377458305149), (-30219482083787), (-148349019824168), (-885938036945521)],
    ![(-36110744139440), (-369282939379622), (-101421777515166), (-605689276422661)],
    ![(-11251499757085), (-46088297793247), (-134121292169524), (-1050605858133244)]]
  y0 := 150397666032789
  hy := 41002659926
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
  v0 := ![78930756199614, 48554071197009, 69059915512784, 47314691637371]
  sl := ![(-384571484886173), (-298373567497387), (-356372825455853), (-305334136421874)]
  r := ![25628715870, 27298098336, 26039466663, 26385099516]
  C := ![![(-54123291236949), (-221952890627599), (-93558971623935), (-559599513462298)],
    ![(-7366970178533), (-30211029095296), (-148165146269026), (-886212645618756)],
    ![(-36050542013293), (-369234694140090), (-101306753282058), (-605940925419299)],
    ![(-11239194660415), (-46090540434508), (-133941233431637), (-1050792465445774)]]
  y0 := 150470702020781
  hy := 32033328066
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
  v0 := ![78832271516178, 48477688491819, 68968665648704, 47236533078097]
  sl := ![(-384654399303170), (-298222327778157), (-356344713569838), (-305132282538959)]
  r := ![43565633187, 46389989308, 44256597508, 44864657606]
  C := ![![(-54034329050588), (-221838482669249), (-93475553886421), (-559957450467570)],
    ![(-7356611889215), (-30202644277531), (-147983644584755), (-886483587283841)],
    ![(-35991178522519), (-369187147912114), (-101193173938322), (-606189204848944)],
    ![(-11227037166343), (-46092714272830), (-133763543492804), (-1050976551261278)]]
  y0 := 150542777008929
  hy := 40041660082
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((149826632477841 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((150582818669011 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((149897074511217 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 149861853494529 35221016688 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((149985127052937 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 149941100782077 44026270860 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((150053918101155 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 150019522577046 34395524109 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((150139906911427 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 150096912506291 42994405136 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((150207085669451 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 150173496290439 33589379012 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((150291059116981 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 150249072393216 41986723765 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((150356663372863 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 150323861244922 32802127941 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((150438668692715 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 150397666032789 41002659926 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((150502735348847 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 150470702020781 32033328066 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 150542777008929 40041660082 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0100
#print axioms Run.R_T1a_0100.cover
