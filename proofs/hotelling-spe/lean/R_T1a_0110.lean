import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0110

def b0 : BoxData 4 where
  v0 := ![78734791829524, 48402139545285, 68878373375303, 47159239525589]
  sl := ![(-384736329755790), (-298072806809626), (-356317012717464), (-304932744801654)]
  r := ![24337883290, 25927425212, 24724606797, 25052624561]
  C := ![![(-53946341796280), (-221725277952110), (-93392885436556), (-560311648385462)],
    ![(-7346353540286), (-30194304681597), (-147803987144588), (-886751654452172)],
    ![(-35932478761453), (-369140159526258), (-101080710754388), (-606434841348166)],
    ![(-11214992330166), (-46094826986178), (-133587704155342), (-1051158655307815)]]
  y0 := 150614101215949
  hy := 31282546938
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
  v0 := ![78638574432299, 48327621789617, 68789276025003, 47083012535628]
  sl := ![(-384817064773052), (-297925392531672), (-356289791318795), (-304736040237435)]
  r := ![41297988195, 43981554381, 41947152887, 42522172085]
  C := ![![(-53859559274832), (-221613573937916), (-93311188123118), (-560661175646405)],
    ![(-7336222433221), (-30186033723996), (-147626648436677), (-887016143873741)],
    ![(-35874595491386), (-369093850217322), (-100969662159565), (-606677190909936)],
    ![(-11203092350365), (-46096874321827), (-133414178214693), (-1051338301081286)]]
  y0 := 150684486946559
  hy := 39103183672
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
  v0 := ![78543339439622, 48253916532194, 68701113459176, 47007627973768]
  sl := ![(-384896843883354), (-297779649592507), (-356262965612482), (-304541587253411)]
  r := ![23112887080, 24627539473, 23477684666, 23789490277]
  C := ![![(-53773726665982), (-221503044389917), (-93230227865796), (-561007052215786)],
    ![(-7326189317180), (-30177808720831), (-147451112888286), (-887277829101423)],
    ![(-35817358217046), (-369048082560691), (-100859706676638), (-606916962720073)],
    ![(-11191303009238), (-46098863533005), (-133242459610008), (-1051516015184611)]]
  y0 := 150754139492474
  hy := 30549362243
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
  v0 := ![78449338198858, 48181216420812, 68614117421457, 46933282462792]
  sl := ![(-384975461095721), (-297635956291087), (-356236601951023), (-304349889920389)]
  r := ![39152398316, 41700108658, 39760906882, 40304292203]
  C := ![![(-53689068185647), (-221393979755199), (-93150221811765), (-561348368382524)],
    ![(-7316280884836), (-30169652721480), (-147277844054988), (-887536023545160)],
    ![(-35760915941339), (-369002974711523), (-100751136010406), (-607153528055085)],
    ![(-11179655809415), (-46100790637328), (-133073000284962), (-1051691332497284)]]
  y0 := 150822875557520
  hy := 38186702803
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
  v0 := ![78356297251642, 48109308130120, 68528033917311, 46859757444406]
  sl := ![(-385053149583765), (-297493888421538), (-356210619304140), (-304160381663091)]
  r := ![21952251233, 23394713237, 22295897573, 22592005480]
  C := ![![(-53605335291868), (-221286061519697), (-93070940611931), (-561686120124646)],
    ![(-7306468519128), (-30161543313036), (-147106338151131), (-887791482267031)],
    ![(-35705102459758), (-368958392878548), (-100643635788790), (-607387579084988)],
    ![(-11168117247458), (-46102662483583), (-132905306032311), (-1051864766833969)]]
  y0 := 150890895621887
  hy := 29833361564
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
  v0 := ![78264462135288, 48038379643068, 68443089233928, 46787244733939]
  sl := ![(-385129708684438), (-297353814895627), (-356185082028322), (-303973553940824)]
  r := ![37122091040, 39543167108, 37694089300, 38208158998]
  C := ![![(-53522746755892), (-221179573282279), (-92992596798624), (-562019419075410)],
    ![(-7296778316557), (-30153503177857), (-146937048046915), (-888043534936592)],
    ![(-35650063113600), (-368914452221356), (-100537491136713), (-607618502000914)],
    ![(-11156718143607), (-46104475345561), (-132739818198358), (-1052035864178847)]]
  y0 := 150958020685406
  hy := 37291701955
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
  v0 := ![78173565673915, 47968222864050, 68359035374243, 46715531202811]
  sl := ![(-385205365398241), (-297215322341513), (-356159911720392), (-303788854771860)]
  r := ![20845218797, 22216490356, 21168679756, 21448446635]
  C := ![![(-53441060152064), (-221074204066312), (-92914965679176), (-562349237793852)],
    ![(-7287182281689), (-30145510179372), (-146769481482267), (-888292918580387)],
    ![(-35595635873194), (-368871022474534), (-100432394642271), (-607846972380148)],
    ![(-11145425696059), (-46106235687041), (-132576054152750), (-1052205125885419)]]
  y0 := 151024446529512
  hy := 29134142151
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
  v0 := ![78083847727053, 47899021227587, 68276093298178, 46644803981033]
  sl := ![(-385279924242588), (-297078770530124), (-356135170809529), (-303606763338990)]
  r := ![35200678682, 37501630531, 35738527723, 36224976333]
  C := ![![(-53360488943460), (-220970230784879), (-92838255256909), (-562674708755584)],
    ![(-7277705927278), (-30137586633419), (-146604080883881), (-888538978737199)],
    ![(-35541962512306), (-368828215883602), (-100328624992388), (-608072390968796)],
    ![(-11134270055947), (-46107940024512), (-132414444892864), (-1052372108770876)]]
  y0 := 151089998349351
  hy := 36417677688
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
  v0 := ![77971675895115, 47812563879917, 68172423787078, 46556454554623]
  sl := ![(-385372979635975), (-296908245694984), (-356104381496806), (-303379396343296)]
  r := ![100400243335, 106752725047, 101944953442, 103595176008]
  C := ![![(-53259831561557), (-220840277407018), (-92742226557246), (-563081536416642)],
    ![(-7265851319621), (-30127632288297), (-146397275934836), (-888846495503486)],
    ![(-35474923390604), (-368774779636574), (-100198834825019), (-608354100983366)],
    ![(-11120309065027), (-46110024511323), (-132212433368370), (-1052580765701440)]]
  y0 := 151171938124149
  hy := 45522097110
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
  v0 := ![77860645874993, 47727055971910, 68069842968610, 46469090553605]
  sl := ![(-385464908952819), (-296739676897311), (-356074062140616), (-303154667503354)]
  r := ![33411429480, 35601275241, 33916534388, 34377576810]
  C := ![![(-53160284580901), (-220711692124680), (-92647044393720), (-563484114428940)],
    ![(-7254110210297), (-30117727021136), (-146192566011151), (-889150745541447)],
    ![(-35408639954618), (-368721978475459), (-100070311356814), (-608632807927378)],
    ![(-11106475531803), (-46112036974428), (-132012526251245), (-1052787171347078)]]
  y0 := 151253024359625
  hy := 35564138366
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((150582818669011 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((151288588497991 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((150645383762887 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 150614101215949 31282546938 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((150723590130231 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 150684486946559 39103183672 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((150784688854717 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 150754139492474 30549362243 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((150861062260323 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 150822875557520 38186702803 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((150920728983451 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 150890895621887 29833361564 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((150995312387361 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 150958020685406 37291701955 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((151053580671663 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 151024446529512 29134142151 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((151126416027039 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 151089998349351 36417677688 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((151217460221259 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 151171938124149 45522097110 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 151253024359625 35564138366 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0110
#print axioms Run.R_T1a_0110.cover
