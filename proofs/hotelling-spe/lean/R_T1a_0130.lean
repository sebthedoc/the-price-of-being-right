import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0130

def b0 : BoxData 4 where
  v0 := ![76721738302691, 46853899042693, 67019499204287, 45577846241843]
  sl := ![(-386397613632195), (-295022990803485), (-355771914294263), (-300867814786954)]
  r := ![43871686771, 46768142583, 44492892632, 45115425821]
  C := ![![(-52144057599747), (-219395278390221), (-91663215154112), (-567607497842805)],
    ![(-7133271605053), (-30013124825008), (-144092148945701), (-892263968532563)],
    ![(-34732881805852), (-368185507931781), (-98748867866458), (-611484091085534)],
    ![(-10963739077586), (-46129754718904), (-129964700340495), (-1054897289509366)]]
  y0 := 152083671872469
  hy := 39484125258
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
  v0 := ![76625180804252, 46780200810781, 66930606919895, 45502693564836]
  sl := ![(-386475828035125), (-294878472976727), (-355747029131226), (-300675449016678)]
  r := ![24472634485, 26102303881, 24821442067, 25157218667]
  C := ![![(-52058307968687), (-219283884569282), (-91579181382990), (-567956577511792)],
    ![(-7122993901008), (-30004005764380), (-143914026233159), (-892527281429810)],
    ![(-34675934121126), (-368140449358750), (-98636578266599), (-611725203957510)],
    ![(-10951568063634), (-46131011183902), (-129791313700191), (-1055075606366187)]]
  y0 := 152154002970584
  hy := 30846972857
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
  v0 := ![76529874654527, 46707507677431, 66842890353536, 45428576836395]
  sl := ![(-386552896814135), (-294735982372878), (-355722576882181), (-300485805338140)]
  r := ![41561618741, 44304613332, 42143599928, 42727113623]
  C := ![![(-51973731547144), (-219173966613306), (-91496141492222), (-568301057318924)],
    ![(-7112844471965), (-29994966503606), (-143738204671124), (-892787087624537)],
    ![(-34619776459932), (-368096038599617), (-98525704975081), (-611963099178236)],
    ![(-10939544164566), (-46132213641701), (-129620209144943), (-1055251525687093)]]
  y0 := 152223408659512
  hy := 38558716071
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
  v0 := ![76435542583545, 46635606337261, 66756093424327, 45355278168335]
  sl := ![(-386629048777214), (-294595098519751), (-355698482216032), (-300298323385648)]
  r := ![23219255827, 24762357315, 23546392406, 23860063373]
  C := ![![(-51890080031617), (-219065203543126), (-91413857310671), (-568641942369020)],
    ![(-7102793988605), (-29985982096974), (-143564173012817), (-893044146678632)],
    ![(-34564243495294), (-368052144001262), (-98415926871922), (-612198472560948)],
    ![(-10927632784401), (-46133366892108), (-129450887634918), (-1055425562779720)]]
  y0 := 152292091372513
  hy := 30123996930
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
  v0 := ![76342433520778, 46564684754507, 66670444311681, 45282988783035]
  sl := ![(-386704087451779), (-294456187433298), (-355674804642170), (-300113489500189)]
  r := ![39399699122, 42005411463, 39946144097, 40497699231]
  C := ![![(-51807571978080), (-218957881203575), (-91332549299264), (-568978335952080)],
    ![(-7092869164748), (-29977077571297), (-143392390759997), (-893297783854491)],
    ![(-34509479876208), (-368008879016558), (-98307535045589), (-612430706587546)],
    ![(-10915865730266), (-46134469162403), (-129283794765727), (-1055597261786197)]]
  y0 := 152359870365605
  hy := 37654996162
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
  v0 := ![76250276569192, 46494534853226, 66585692978388, 45211496205884]
  sl := ![(-386778235547683), (-294318839347275), (-355651471300376), (-299930757724668)]
  r := ![22051780655, 23520753041, 22359701040, 22657250923]
  C := ![![(-51725965194273), (-218851686207028), (-91251984145243), (-569311219557809)],
    ![(-7083041311355), (-29968228309361), (-143222358369078), (-893548740608902)],
    ![(-34455324421822), (-367966115449893), (-98200215499919), (-612660480435295)],
    ![(-10904209132611), (-46135524904429), (-129118443193610), (-1055767125564943)]]
  y0 := 152426943327518
  hy := 29417965751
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
  v0 := ![76159314900002, 46425340049326, 66502062233870, 45140986987928]
  sl := ![(-386851301692809), (-294183411230469), (-355628539901702), (-299750602268371)]
  r := ![37354012750, 39829531056, 37867258955, 38388715411]
  C := ![![(-51645472931665), (-218746897660527), (-91172377597950), (-569639717503626)],
    ![(-7073336541988), (-29959458919389), (-143054524741491), (-893796358154762)],
    ![(-34401918233879), (-367923963889783), (-98094252742932), (-612887191201974)],
    ![(-10892694105960), (-46136532547519), (-128955268062575), (-1055934709105499)]]
  y0 := 152493133750457
  hy := 36772457188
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
  v0 := ![76069283845969, 46356897362600, 66419307940610, 45071253926318]
  sl := ![(-386923502674350), (-294049503725774), (-355605939962085), (-299572491178789)]
  r := ![20944633086, 22343143496, 21234553623, 21516877301]
  C := ![![(-51565858951953), (-218643209586377), (-91093501123689), (-569964788222401)],
    ![(-7063726795413), (-29950745116635), (-142888401776382), (-894041360286832)],
    ![(-34349104166437), (-367882299497048), (-97989339755430), (-613111501839429)],
    ![(-10881287494204), (-46137496213951), (-128793793451457), (-1056100503132152)]]
  y0 := 152558634689823
  hy := 28728482178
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
  v0 := ![75980420951330, 46289385773983, 66337647665038, 45002479019243]
  sl := ![(-386994652078689), (-293917464990590), (-355583727456479), (-299396886854062)]
  r := ![35418119716, 37770160432, 35900341152, 36393447868]
  C := ![![(-51487331334931), (-218540894513510), (-91015565849220), (-570285576565067)],
    ![(-7054237597618), (-29942111092643), (-142724428015199), (-894283103786966)],
    ![(-34297019864753), (-367841230073192), (-97885754607618), (-613332823710514)],
    ![(-10870019732920), (-46138414522958), (-128634444297852), (-1056264073218258)]]
  y0 := 152623273774723
  hy := 35910602722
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
  v0 := ![75892467638543, 46222607268990, 66256843028862, 44934460197883]
  sl := ![(-387064960940311), (-293786905789702), (-355561834186474), (-299223270955336)]
  r := ![19894638026, 21226179828, 20167694356, 20435641291]
  C := ![![(-51409659643359), (-218439653697031), (-90938347940783), (-570603018452460)],
    ![(-7044841502861), (-29933532898503), (-142562126544767), (-894522295219359)],
    ![(-34245512109952), (-367800634037914), (-97783197112811), (-613551803941222)],
    ![(-10858858366566), (-46139291284810), (-128476755836047), (-1056425898260137)]]
  y0 := 152687239535821
  hy := 28055158376
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((152044187747211 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((152715294694197 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((152123155997727 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 152083671872469 39484125258 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((152184849943441 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 152154002970584 30846972857 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((152261967375583 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 152223408659512 38558716071 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((152322215369443 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 152292091372513 30123996930 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((152397525361767 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 152359870365605 37654996162 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((152456361293269 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 152426943327518 29417965751 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((152529906207645 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 152493133750457 36772457188 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((152587363172001 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 152558634689823 28728482178 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((152659184377445 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 152623273774723 35910602722 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 152687239535821 28055158376 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0130
#print axioms Run.R_T1a_0130.cover
