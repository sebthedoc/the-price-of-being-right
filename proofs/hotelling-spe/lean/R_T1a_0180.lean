import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0180

def b0 : BoxData 4 where
  v0 := ![71972310471414, 43287743545745, 62674505820123, 41954208697637]
  sl := ![(-390085217574525), (-288090440843489), (-354674647542458), (-291670044780962)]
  r := ![35893188806, 38352374017, 36273556295, 36782384080]
  C := ![![(-47999368406103), (-213953669590158), (-87416651825698), (-584691469932033)],
    ![(-6622335955353), (-29518577555418), (-135322121343871), (-905110049291654)],
    ![(-31992021551169), (-366042167866704), (-93180102354494), (-623240651251420)],
    ![(-10352572421714), (-46145833432299), (-121477938468398), (-1063572990782283)]]
  y0 := 155526791532217
  hy := 34917535820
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
  v0 := ![71886107198508, 43224098440533, 62596136152639, 41889776979479]
  sl := ![(-390149137220796), (-287967731459324), (-354656996185925), (-291507847666771)]
  r := ![20096233415, 21479730078, 20310935667, 20583766442]
  C := ![![(-47925489006733), (-213855587210296), (-87337476389391), (-585000019768554)],
    ![(-6612971590699), (-29508742676268), (-135162783089139), (-905341372889996)],
    ![(-31943362854281), (-366004564527423), (-93078197123627), (-623452261370325)],
    ![(-10341250779245), (-46145262233500), (-121324674523205), (-1063728837256911)]]
  y0 := 155588988392896
  hy := 27279324859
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
  v0 := ![71801024342976, 43161317343890, 62518801480855, 41826228168727]
  sl := ![(-390212120752790), (-287846718964587), (-354639648934383), (-291347916176813)]
  r := ![34008617340, 36336337262, 34364471133, 34840660726]
  C := ![![(-47852615883996), (-213758802750379), (-87259257853106), (-585304509387642)],
    ![(-6603726182405), (-29499005986719), (-135005510267058), (-905569631184707)],
    ![(-31895373004165), (-365967492683516), (-92977588281158), (-623661065105110)],
    ![(-10330068566860), (-46144668340270), (-121173429101445), (-1063882607698232)]]
  y0 := 155650366873828
  hy := 34099156073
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
  v0 := ![71716814256914, 43099216185441, 62442276094825, 41763375642526]
  sl := ![(-390274355172586), (-287727047224541), (-354622552465406), (-291189778889837)]
  r := ![19088751835, 20405701311, 19290682451, 19549497956]
  C := ![![(-47780535268308), (-213663033658580), (-87181771130055), (-585605826974775)],
    ![(-6594572938280), (-29489340204405), (-134849845303638), (-905795490879100)],
    ![(-31847910967175), (-365930842810769), (-92877984014139), (-623867672465754)],
    ![(-10318993521859), (-46144051082783), (-121023761024249), (-1064034751744703)]]
  y0 := 155711105995582
  hy := 26639965681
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
  v0 := ![71633699042420, 43037957455521, 62366761231207, 41701383563591]
  sl := ![(-390335679925443), (-287609028076411), (-354605749120890), (-291033847141687)]
  r := ![32249004595, 34460344262, 32582936345, 33033146186]
  C := ![![(-47709435654107), (-213568531702027), (-87105223104195), (-585903179673502)],
    ![(-6585536114011), (-29479771853451), (-134696198951459), (-906018358522444)],
    ![(-31801100609550), (-365894709998437), (-92779648024750), (-624071540711904)],
    ![(-10308055131716), (-46143413121565), (-120876064108702), (-1064184870118005)]]
  y0 := 155771045918364
  hy := 33299957101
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
  v0 := ![71529786675754, 42961419371656, 62272372671814, 41623940138645]
  sl := ![(-390412208937116), (-287461612667698), (-354584839909469), (-290839106344159)]
  r := ![92731952887, 98878589305, 93702263747, 95229595348]
  C := ![![(-47620606620604), (-213450414053024), (-87009425171835), (-586274870403351)],
    ![(-6574234504413), (-29467769871741), (-134504099696928), (-906296915107790)],
    ![(-31742625557881), (-365849592491971), (-92656669018767), (-624326347561803)],
    ![(-10294369495400), (-46142575392083), (-120691445570970), (-1064372485215107)]]
  y0 := 155845970821841
  hy := 41624946376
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
  v0 := ![71426936694121, 42885717172886, 62178972791977, 41547354421227]
  sl := ![(-390487801821337), (-287315851095533), (-354564252075632), (-290646583796042)]
  r := ![30610842388, 32714382773, 30923621806, 31349848280]
  C := ![![(-47532752620775), (-213333537508039), (-86914501717215), (-586642689328780)],
    ![(-6563044555978), (-29455847489416), (-134313956346663), (-906572539781211)],
    ![(-31684800988125), (-365804997856528), (-92534906579045), (-624578469412846)],
    ![(-10280812607016), (-46141702320716), (-120508753028636), (-1064558110439360)]]
  y0 := 155920115257573
  hy := 32519489356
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
  v0 := ![71325420498484, 42811048681820, 62086807161332, 41471826103121]
  sl := ![(-390562264438112), (-287172122303745), (-354544035824882), (-290456778919341)]
  r := ![69149271558, 73811122057, 69846322308, 70935428437]
  C := ![![(-47446103073037), (-213218209255142), (-86820706973184), (-587005668641562)],
    ![(-6551995970321), (-29444037705018), (-134126270933888), (-906844508606274)],
    ![(-31627777523362), (-365761041410839), (-92414683503128), (-624827244251854)],
    ![(-10267420655743), (-46140797749329), (-120328467185131), (-1064741258976513)]]
  y0 := 155993284108624
  hy := 40649361695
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
  v0 := ![71224942725338, 42737194753342, 61995606750011, 41397133086240]
  sl := ![(-390635818660838), (-287030002567156), (-354524128321299), (-290269131081698)]
  r := ![29058061287, 31059189555, 29351128205, 29754732156]
  C := ![![(-47360403512891), (-213104092547368), (-86727771706453), (-587364867157870)],
    ![(-6541056769510), (-29432307661566), (-133940497659941), (-907113616170963)],
    ![(-31571387336249), (-365717592965725), (-92295651454465), (-625073399087077)],
    ![(-10254155082755), (-46139860551563), (-120150062139913), (-1064922466626088)]]
  y0 := 156065690784142
  hy := 31757313823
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
  v0 := ![71125768495377, 42664348413733, 61905611352313, 41323470171934]
  sl := ![(-390708275503608), (-286889861504683), (-354504578193564), (-290084127260378)]
  r := ![64776684596, 69154178738, 65419437973, 66433694192]
  C := ![![(-47275877773858), (-212991487328942), (-86635944705301), (-587719339735195)],
    ![(-6530255980080), (-29420689775221), (-133757126975237), (-907379155593746)],
    ![(-31515777355478), (-365674764934671), (-92178125926439), (-625316287503923)],
    ![(-10241051284842), (-46138894668533), (-119974007313024), (-1065101258081471)]]
  y0 := 156137144740243
  hy := 39696642278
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

theorem cover (y x : ℝ) (h1 : ((155491873996397 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((156176841382521 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((155561709068037 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 155526791532217 34917535820 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((155616267717755 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 155588988392896 27279324859 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((155684466029901 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 155650366873828 34099156073 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((155737745961263 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 155711105995582 26639965681 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((155804345875465 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 155771045918364 33299957101 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((155887595768217 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 155845970821841 41624946376 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((155952634746929 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 155920115257573 32519489356 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((156033933470319 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 155993284108624 40649361695 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((156097448097965 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 156065690784142 31757313823 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 156137144740243 39696642278 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0180
#print axioms Run.R_T1a_0180.cover
