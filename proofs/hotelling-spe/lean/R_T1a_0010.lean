import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0010

def b0 : BoxData 4 where
  v0 := ![87135737214206, 55121717418297, 76764486684795, 54079987911624]
  sl := ![(-377171729645590), (-311669834174458), (-359200628881906), (-323149617801824)]
  r := ![39346830, 59756376, 42942475, 54946987]
  C := ![![(-61787212257574), (-231623904447710), (-100132001443460), (-529434745108861)],
    ![(-8207146529181), (-30766420008378), (-163255660090131), (-863192760969654)],
    ![(-41222136488279), (-373486639929783), (-110604105220210), (-584804612023265)],
    ![(-12210797939231), (-45775049427968), (-148880439197914), (-1035022985134758)]]
  y0 := 144408086772564
  hy := 582076585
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
  v0 := ![87133982271429, 55120267259603, 76762815365178, 54078484341156]
  sl := ![(-377173416474793), (-311666827504707), (-359199912031700), (-323145577516641)]
  r := ![42474423, 63096237, 46148783, 58197893]
  C := ![![(-61785516713944), (-231621803583214), (-100130678126787), (-529441277696436)],
    ![(-8206972011721), (-30766331017552), (-163252439653379), (-863197791666838)],
    ![(-41220978160189), (-373485661683657), (-110602154475233), (-584809242050670)],
    ![(-12210598825578), (-45775143969511), (-148877214968659), (-1035026464054726)]]
  y0 := 144409396444880
  hy := 727595731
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
  v0 := ![87131788581922, 55118454580909, 76760726220349, 54076604904507]
  sl := ![(-377175524959094), (-311663069256435), (-359199016037657), (-323140527284870)]
  r := ![47346235, 68290425, 51142057, 63255240]
  C := ![![(-61783397309636), (-231619177510835), (-100129023921012), (-529449443418347)],
    ![(-8206753860528), (-30766219760998), (-163248414082280), (-863204079997562)],
    ![(-41219530277132), (-373484438916118), (-110599716006992), (-584815029539514)],
    ![(-12210349927133), (-45775262131806), (-148873184679275), (-1035030812653448)]]
  y0 := 144411033535274
  hy := 909494663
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
  v0 := ![87129046452796, 55116188763281, 76758114796643, 54074255650002]
  sl := ![(-377178160482901), (-311658371585013), (-359197896152466), (-323134214690001)]
  r := ![54939688, 76375935, 58923362, 71129615]
  C := ![![(-61780748093668), (-231615894933235), (-100126956070147), (-529459650551116)],
    ![(-8206481164712), (-30766080662144), (-163243382079094), (-863211940347290)],
    ![(-41217720465580), (-373482910519373), (-110596667863851), (-584822263829620)],
    ![(-12210038794111), (-45775409811804), (-148868146813146), (-1035036248321800)]]
  y0 := 144413079898265
  hy := 1136868328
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
  v0 := ![87125618764445, 55113356539274, 76754850528459, 54071319146409]
  sl := ![(-377181454760206), (-311652499712777), (-359196496463718), (-323126324250833)]
  r := ![66781328, 88971932, 71056095, 83399012]
  C := ![![(-61777436635294), (-231611791731345), (-100124371110246), (-529472409436439)],
    ![(-8206140284278), (-30765906744575), (-163237092013686), (-863221765684978)],
    ![(-41215458267181), (-373481000121367), (-110592857594551), (-584831306581418)],
    ![(-12209649862259), (-45775594376064), (-148861849473611), (-1035043042782186)]]
  y0 := 144415637852003
  hy := 1421085410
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
  v0 := ![87121334111908, 55109816334303, 76750770211116, 54067648617751]
  sl := ![(-377185572407686), (-311645160211568), (-359194747114857), (-323116461677482)]
  r := ![85255518, 108606806, 89982088, 102527632]
  C := ![![(-61773297408546), (-231606662760396), (-100121139681750), (-529488357995236)],
    ![(-8205714167073), (-30765689278854), (-163229229335956), (-863234047201693)],
    ![(-41212630622357), (-373478612276846), (-110588094616728), (-584842609848024)],
    ![(-12209163673109), (-45775825025539), (-148853977788457), (-1035051535662308)]]
  y0 := 144418835294175
  hy := 1776356762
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
  v0 := ![87115978230464, 55105391195332, 76745669842381, 54063060614475]
  sl := ![(-377190719155845), (-311635986364807), (-359192560838230), (-323104134203853)]
  r := ![114086865, 139229302, 119515532, 132364046]
  C := ![![(-61768123525445), (-231600251595781), (-100117100038925), (-529508293618982)],
    ![(-8205181494534), (-30765417339256), (-163219400838849), (-863249398854838)],
    ![(-41209096227517), (-373475627710198), (-110582140673848), (-584856738660810)],
    ![(-12208555898644), (-45776113250103), (-148844138165251), (-1035062151457286)]]
  y0 := 144422832096889
  hy := 2220445952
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
  v0 := ![87110678067510, 55101012279790, 76740622633045, 54058520575212]
  sl := ![(-377195811951648), (-311626908658306), (-359190397783125), (-323091935954070)]
  r := ![82926468, 106153142, 87597958, 100131768]
  C := ![![(-61763003701384), (-231593907267790), (-100113102085013), (-529528021498258)],
    ![(-8204654342190), (-30765148114823), (-163209674557924), (-863264590329484)],
    ![(-41205598825574), (-373472674494157), (-110576248509935), (-584870720002703)],
    ![(-12207954413566), (-45776398376840), (-148834401019794), (-1035072656337356)]]
  y0 := 144426787266241
  hy := 1734723400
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
  v0 := ![87105447573390, 55096691106604, 76735641864152, 54054040441339]
  sl := ![(-377200837405000), (-311617950960214), (-359188263625927), (-323079898999988)]
  r := ![110428955, 135366367, 115770195, 128594326]
  C := ![![(-61757951403762), (-231587646470108), (-100109156354756), (-529547489720514)],
    ![(-8204134098292), (-30764882318179), (-163200076094463), (-863279581657510)],
    ![(-41202147613965), (-373469760391064), (-110570433639228), (-584884517091228)],
    ![(-12207360802195), (-45776679658768), (-148824791976816), (-1035083022669976)]]
  y0 := 144430690393891
  hy := 2168404250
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
  v0 := ![87098909357748, 55091289814791, 76729415944648, 54048440508710]
  sl := ![(-377207118757909), (-311606754626594), (-359185596539328), (-323064853914183)]
  r := ![153360915, 180944183, 159743877, 173005043]
  C := ![![(-61751636255693), (-231579820546057), (-100104223659725), (-529571824887103)],
    ![(-8203483754627), (-30764549912213), (-163188077791769), (-863298320456134)],
    ![(-41197833839526), (-373466118118120), (-110563164722232), (-584901763049212)],
    ![(-12206618731302), (-45777031131033), (-148812780648169), (-1035095980131409)]]
  y0 := 144435569303453
  hy := 2710505312
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1a.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1a.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1a.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1a.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1a.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((144407504695979 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((144438279808765 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((144408668849149 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 144408086772564 582076585 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((144410124040611 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 144409396444880 727595731 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((144411943029937 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 144411033535274 909494663 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((144414216766593 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 144413079898265 1136868328 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((144417058937413 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 144415637852003 1421085410 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((144420611650937 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 144418835294175 1776356762 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((144425052542841 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 144422832096889 2220445952 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((144428521989641 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 144426787266241 1734723400 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((144432858798141 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 144430690393891 2168404250 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 144435569303453 2710505312 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0010
#print axioms Run.R_T1a_0010.cover
