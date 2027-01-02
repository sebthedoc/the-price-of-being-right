import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0220

def b0 : BoxData 5 where
  v0 := ![92494091700630, 59737185699215, 184570519978594, 81953230201505, 58847238888940]
  sl := ![(-361226267132355), (-324606518356979), (-484216043065342), (-355984679874960), (-334067479050482)]
  r := ![39897852860, 31273591970, 54471184181, 32039489523, 31978711762]
  C := ![![491561579994462, (-302462746009719), 7492853983254, (-106956582823605), (-535674366411184)],
    ![64149717433583, (-39471961358184), 977831639735, (-172330603743676), (-838769260618217)],
    ![59520760890779, (-36623718199896), 221614241192510, (-280308460414793), (-1846617532295418)],
    ![111782915165344, (-202569996548194), 5018229271367, (-118088988867448), (-584295224652540)],
    ![93946893760967, (-57806461331550), 1432028835816, (-159408037343076), (-1028494709994370)]]
  y0 := 140323954548749
  hy := 34766777241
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
  v0 := ![92414589581112, 59665789863819, 184463992040193, 81874903301483, 58773758269520]
  sl := ![(-361475576893668), (-324406441040702), (-484159925019283), (-356034042449910), (-333896897749765)]
  r := ![22308474993, 17504030617, 30432620257, 17914351388, 17876837106]
  C := ![![491825322535700, (-302548457890242), 7383364471750, (-106857376132260), (-535612005585340)],
    ![64200211282793, (-39493035494175), 963784370883, (-172193177843332), (-839130718305052)],
    ![59585916483956, (-36654532245824), 221749872519994, (-280284006654481), (-1848579863947536)],
    ![111910245181194, (-202610216919488), 4944480919350, (-117978426159451), (-584323827363573)],
    ![94042913158828, (-57850901627059), 1411788031281, (-159250300957528), (-1028613698852179)]]
  y0 := 140385882870709
  hy := 27161544719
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
  v0 := ![92336079789207, 59595376588640, 184358877881354, 81797596371983, 58701281275445]
  sl := ![(-361721415469425), (-324209119169474), (-484104618304141), (-356082751398032), (-333728722642323)]
  r := ![37803680985, 29654426512, 51703691437, 30359564110, 30308868395]
  C := ![![492085689742960, (-302632993133924), 7275180284848, (-106759334864818), (-535549481984313)],
    ![64250114690993, (-39513858914064), 949897908926, (-172057548481716), (-839487651282356)],
    ![59650314567889, (-36684979090715), 221883929357874, (-280259870312438), (-1850519996099575)],
    ![112036149189668, (-202650029796295), 4871628457395, (-117869220082537), (-584351417075796)],
    ![94137832484587, (-57894823210225), 1391769192288, (-159094576205799), (-1028730528313851)]]
  y0 := 140446996346326
  hy := 33951930898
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
  v0 := ![92258335282826, 59525738947333, 184254870475147, 81721084312522, 58629595178452]
  sl := ![(-361964505344858), (-324013972575327), (-484049958820150), (-356130948501868), (-333562457133265)]
  r := ![21177815252, 16629274062, 28941915628, 17007480411, 16975805121]
  C := ![![492343436859982, (-302716599448729), 7167990914990, (-106662178416720), (-535486647585798)],
    ![64299570275789, (-39534491175592), 936132587679, (-171923320801937), (-839841094223574)],
    ![59714139198528, (-36715145981172), 222016795938607, (-280235981685798), (-1852443471428098)],
    ![112160985320910, (-202689546672533), 4799462043898, (-117761055985804), (-584378096615121)],
    ![94231922398981, (-57938351509392), 1371915441720, (-158940411435783), (-1028845559549439)]]
  y0 := 140507473223237
  hy := 26524946013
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
  v0 := ![92181562546859, 59457058683070, 184152243093280, 81645568839189, 58558887324566]
  sl := ![(-362204212185579), (-323821510286386), (-483996087698394), (-356178506666299), (-333398532847627)]
  r := ![35823565615, 28121979317, 49080673101, 28771066583, 28729389800]
  C := ![![492597881585560, (-302799057963025), 7062083332823, (-106566167659428), (-535423701243930)],
    ![64348445045945, (-39554876847178), 922525447713, (-171790848730306), (-840190110717985)],
    ![59777218750599, (-36744952022672), 222148115988800, (-280212404292546), (-1854345114521404)],
    ![112284416210078, (-202728659060841), 4728174168937, (-117654222262605), (-584403817575385)],
    ![94324929284071, (-57981369383305), 1352280502755, (-158788214811817), (-1028958509775899)]]
  y0 := 140567154351766
  hy := 33156182516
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
  v0 := ![92105539512344, 59389133998613, 184050695983977, 81570830059153, 58488950210720]
  sl := ![(-362441240451862), (-323631166549083), (-483942845171966), (-356225564364620), (-333236465899524)]
  r := ![20106254242, 15799507828, 27525791512, 16147993842, 16121599235]
  C := ![![492849762152891, (-302880610327255), 6957153419629, (-106471027628779), (-535360492168796)],
    ![64396878783927, (-39575074286422), 909037601008, (-171659746556189), (-840535712493341)],
    ![59839733630222, (-36774482683263), 222278266016199, (-280189069980986), (-1856230360155077)],
    ![112406793217978, (-202767476654795), 4657559432656, (-117548410966820), (-584428676318640)],
    ![94417118544742, (-58023999778863), 1332808554651, (-158637544828452), (-1029069727958737)]]
  y0 := 140626213801872
  hy := 25903267590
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
  v0 := ![92030468043135, 59322142201871, 183950495965924, 81497065004980, 58419966643785]
  sl := ![(-362674971620198), (-323443437986194), (-483890368784700), (-356271997545283), (-333076677167277)]
  r := ![33951082825, 26671471685, 46594436361, 27268850710, 27235233411]
  C := ![![493098411953395, (-302961043072704), 6853481955658, (-106377013616179), (-535297218702043)],
    ![64444741347408, (-39595029279889), 895705322213, (-171530359920981), (-840876983918559)],
    ![59901515849055, (-36803658830240), 222406897148970, (-280166040734799), (-1858094137801215)],
    ![112527785883084, (-202805893042888), 4587806123103, (-117443904092301), (-584452628241504)],
    ![94508241877550, (-58066128067141), 1313552253804, (-158488800314046), (-1029178940479665)]]
  y0 := 140684496153949
  hy := 32379084487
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
  v0 := ![91956130943496, 59255886491163, 183851350388082, 81424058872586, 58351734211809]
  sl := ![(-362906092580685), (-323257772878759), (-483838502975747), (-356317941443671), (-332918695121837)]
  r := ![19090614753, 15012364935, 26180468781, 15333344491, 15311723557]
  C := ![![493344552564946, (-303040591937379), 6750771105480, (-106283856214606), (-535233727631082)],
    ![64492169721945, (-39614799000525), 882490489912, (-171402312055618), (-841214914277932)],
    ![59962742214737, (-36832564179474), 222534378301059, (-280143249928584), (-1859941776011128)],
    ![112647738876560, (-202844016118286), 4518713200025, (-117340400277356), (-584475763577951)],
    ![94598559498544, (-58107874745588), 1294456822848, (-158341549696522), (-1029286484549883)]]
  y0 := 140742171398191
  hy := 25296159755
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
  v0 := ![91882725554132, 59190539851343, 183753519769660, 81352004118702, 58284431295927]
  sl := ![(-363134000214452), (-323074655758769), (-483787381800166), (-356363274980643), (-332762930178379)]
  r := ![32180179228, 25298393036, 44237700217, 25848067117, 25821643826]
  C := ![![493587532722210, (-303119048719387), 6649295577450, (-106191805239094), (-535170216605783)],
    ![64539036561366, (-39634330429406), 869428625990, (-171275940508626), (-841548608275280)],
    ![60023248309812, (-36861121326088), 222660367868143, (-280120758046542), (-1861768307362941)],
    ![112766328526333, (-202881741520036), 4450464833318, (-117238175247575), (-584498041315002)],
    ![94687828325700, (-58149127651375), 1275573867622, (-158196182674893), (-1029392095386867)]]
  y0 := 140799087757639
  hy := 31620199693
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
  v0 := ![91790904039451, 59108908604448, 183631246022941, 81261922786578, 58200346920755]
  sl := ![(-363418642458480), (-322845905698514), (-483723566938673), (-356419933186782), (-332568416861717)]
  r := ![72726863227, 56946435458, 100639916473, 58410772145, 58368591568]
  C := ![![493891366205592, (-303217055560724), 6522289241084, (-106076575322885), (-535089632361660)],
    ![64597707058515, (-39658774926031), 853072069235, (-171117964563990), (-841966021582830)],
    ![60098999844500, (-36896862391006), 222818115248347, (-280092642548050), (-1864055963282524)],
    ![112914865586837, (-202929043081512), 4365064201109, (-117110278354677), (-584525115490842)],
    ![94799608859001, (-58200770925340), 1251915929752, (-158014398941318), (-1029523384295999)]]
  y0 := 140870233206948
  hy := 39525249616
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((140289187771508 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((140909758456564 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((140358721325990 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 140323954548749 34766777241 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((140413044415428 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 140385882870709 27161544719 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((140480948277224 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 140446996346326 33951930898 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((140533998169250 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 140507473223237 26524946013 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((140600310534282 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 140567154351766 33156182516 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((140652117069462 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 140626213801872 25903267590 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((140716875238436 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 140684496153949 32379084487 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((140767467557946 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 140742171398191 25296159755 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((140830707957332 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 140799087757639 31620199693 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 140870233206948 39525249616 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0220
#print axioms Run.R_T1b_0220.cover
