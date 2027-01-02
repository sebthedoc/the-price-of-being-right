import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0910

def b0 : BoxData 4 where
  v0 := ![28226632963635, 14961256402326, 24286896351731, 14092629713014]
  sl := ![(-408766085614415), (-233322913897394), (-351605262688176), (-222971454258263)]
  r := ![9525720120, 10330422462, 9388498992, 9483409978]
  C := ![![(-15799505721781), (-166873243127839), (-38829826955838), (-737886438144662)],
    ![(-2027831973559), (-21417815462392), (-53648415233981), (-1019485306337588)],
    ![(-10890432197823), (-350760210956045), (-38333960105046), (-728463439048098)],
    ![(-4016368368988), (-42420593854723), (-46476445027643), (-1141176239698504)]]
  y0 := 186184639145470
  hy := 11206735637
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T1a.progs 12) b0 = true := by decide +kernel
theorem b0_iii_4_0 : iiiRec (Cert.T1a.progs 12) b0 10 0 4 = true := by decide +kernel
theorem b0_iii_4_1 : iiiRec (Cert.T1a.progs 12) b0 10 1 4 = true := by decide +kernel
theorem b0_iii_2_0 : iiiRec (Cert.T1a.progs 12) b0 11 0 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_0 b0_iii_4_1
theorem b0_iii_4_2 : iiiRec (Cert.T1a.progs 12) b0 10 2 4 = true := by decide +kernel
theorem b0_iii_4_3 : iiiRec (Cert.T1a.progs 12) b0 10 3 4 = true := by decide +kernel
theorem b0_iii_2_1 : iiiRec (Cert.T1a.progs 12) b0 11 1 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_2 b0_iii_4_3
theorem b0_iii_1_0 : iiiRec (Cert.T1a.progs 12) b0 12 0 1 = true := iiiRec_node _ _ _ _ _ b0_iii_2_0 b0_iii_2_1
theorem b0_ok : checkBox (Cert.T1a.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 4 where
  v0 := ![28190014596748, 14940356748976, 24255398774185, 14072657693052]
  sl := ![(-408770340642973), (-233279761893241), (-351605155326608), (-222921012041388)]
  r := ![20609308653, 22284481248, 20309725971, 20517532217]
  C := ![![(-15776608022472), (-166836080838307), (-38782832811117), (-738014002890418)],
    ![(-2024526689072), (-21409170962236), (-53579284813509), (-1019581592964219)],
    ![(-10875139517329), (-350749714442384), (-38285662059448), (-728553142247607)],
    ![(-4010928002789), (-42415169823378), (-46415439046999), (-1141243224515158)]]
  y0 := 186209854300653
  hy := 14008419546
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1a.progs 12) b1 = true := by decide +kernel
theorem b1_iii_4_0 : iiiRec (Cert.T1a.progs 12) b1 10 0 4 = true := by decide +kernel
theorem b1_iii_4_1 : iiiRec (Cert.T1a.progs 12) b1 10 1 4 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1a.progs 12) b1 11 0 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_0 b1_iii_4_1
theorem b1_iii_4_2 : iiiRec (Cert.T1a.progs 12) b1 10 2 4 = true := by decide +kernel
theorem b1_iii_4_3 : iiiRec (Cert.T1a.progs 12) b1 10 3 4 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1a.progs 12) b1 11 1 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_2 b1_iii_4_3
theorem b1_iii_1_0 : iiiRec (Cert.T1a.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1a.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 4 where
  v0 := ![28153777296753, 14919678605821, 24224229305828, 14052898163068]
  sl := ![(-408774533150924), (-233237059151721), (-351605050125961), (-222871101168816)]
  r := ![9049371408, 9815992538, 8918831963, 9009714542]
  C := ![![(-15753954892992), (-166799309212191), (-38736318381176), (-738140242118906)],
    ![(-2021257274864), (-21400614606142), (-53510872483157), (-1019676882610137)],
    ![(-10860009198975), (-350739330146970), (-38237862890071), (-728641919297676)],
    ![(-4005544573290), (-42409799468231), (-46355070061258), (-1141309519828522)]]
  y0 := 186234806797969
  hy := 10944077770
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1a.progs 12) b2 = true := by decide +kernel
theorem b2_iii_4_0 : iiiRec (Cert.T1a.progs 12) b2 10 0 4 = true := by decide +kernel
theorem b2_iii_4_1 : iiiRec (Cert.T1a.progs 12) b2 10 1 4 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1a.progs 12) b2 11 0 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_0 b2_iii_4_1
theorem b2_iii_4_2 : iiiRec (Cert.T1a.progs 12) b2 10 2 4 = true := by decide +kernel
theorem b2_iii_4_3 : iiiRec (Cert.T1a.progs 12) b2 10 3 4 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1a.progs 12) b2 11 1 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_2 b2_iii_4_3
theorem b2_iii_1_0 : iiiRec (Cert.T1a.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1a.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 4 where
  v0 := ![28118016439759, 14899276254679, 24193469971154, 14033402964257]
  sl := ![(-408778652748924), (-233194918051755), (-351604947321150), (-222821852769942)]
  r := ![19341246923, 20917497460, 19059342965, 19254489455]
  C := ![![(-15731605733706), (-166763024893963), (-38690406422968), (-738264823507125)],
    ![(-2018032285127), (-21392168981222), (-53443358349756), (-1019770924305624)],
    ![(-10845080950899), (-350729085294921), (-38190688535726), (-728729536289022)],
    ![(-4000232239389), (-42404497024077), (-46295496883846), (-1141374950891565)]]
  y0 := 186259430972951
  hy := 13680097212
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1a.progs 12) b3 = true := by decide +kernel
theorem b3_iii_4_0 : iiiRec (Cert.T1a.progs 12) b3 10 0 4 = true := by decide +kernel
theorem b3_iii_4_1 : iiiRec (Cert.T1a.progs 12) b3 10 1 4 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1a.progs 12) b3 11 0 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_0 b3_iii_4_1
theorem b3_iii_4_2 : iiiRec (Cert.T1a.progs 12) b3 10 2 4 = true := by decide +kernel
theorem b3_iii_4_3 : iiiRec (Cert.T1a.progs 12) b3 10 3 4 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1a.progs 12) b3 11 1 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_2 b3_iii_4_3
theorem b3_iii_1_0 : iiiRec (Cert.T1a.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1a.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 4 where
  v0 := ![28082627737666, 14879090057251, 24163031055028, 14014115081486]
  sl := ![(-408782712082074), (-233153215685258), (-351604846571550), (-222773122993560)]
  r := ![8597777927, 9328268647, 8473589382, 8560681758]
  C := ![![(-15709495151014), (-166727121933934), (-38644963369392), (-738388110305365)],
    ![(-2014842265116), (-21383809523117), (-53376545569712), (-1019863992135739)],
    ![(-10830311126254), (-350718949905662), (-38144001552691), (-728816248491617)],
    ![(-3994975498870), (-42399247125406), (-46236545708410), (-1141439708265108)]]
  y0 := 186283798646109
  hy := 10687575946
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T1a.progs 12) b4 = true := by decide +kernel
theorem b4_iii_4_0 : iiiRec (Cert.T1a.progs 12) b4 10 0 4 = true := by decide +kernel
theorem b4_iii_4_1 : iiiRec (Cert.T1a.progs 12) b4 10 1 4 = true := by decide +kernel
theorem b4_iii_2_0 : iiiRec (Cert.T1a.progs 12) b4 11 0 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_0 b4_iii_4_1
theorem b4_iii_4_2 : iiiRec (Cert.T1a.progs 12) b4 10 2 4 = true := by decide +kernel
theorem b4_iii_4_3 : iiiRec (Cert.T1a.progs 12) b4 10 3 4 = true := by decide +kernel
theorem b4_iii_2_1 : iiiRec (Cert.T1a.progs 12) b4 11 1 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_2 b4_iii_4_3
theorem b4_iii_1_0 : iiiRec (Cert.T1a.progs 12) b4 12 0 1 = true := iiiRec_node _ _ _ _ _ b4_iii_2_0 b4_iii_2_1
theorem b4_ok : checkBox (Cert.T1a.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 4 where
  v0 := ![28047704332602, 14859173006985, 24132992659469, 13995085122119]
  sl := ![(-408786701081590), (-233112061798910), (-351604748102782), (-222725039871484)]
  r := ![14552356660, 15763941005, 14340417971, 14480865882]
  C := ![![(-15687681127344), (-166691694696072), (-38600109141365), (-738509777965355)],
    ![(-2011695562262), (-21375558297237), (-53310610036786), (-1019955840986842)],
    ![(-10815738489564), (-350708950554048), (-38097924945750), (-728901827442649)],
    ![(-3989788177486), (-42394063685052), (-46178371619614), (-1141503621262028)]]
  y0 := 186307845691987
  hy := 13359469932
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
  v0 := ![28013144378227, 14839466887127, 24103267172106, 13976257435158]
  sl := ![(-408790631982412), (-233071336364301), (-351604651589217), (-222677462961548)]
  r := ![8169621451, 8865829947, 8051469156, 8134994626]
  C := ![![(-15666099839520), (-166656639735853), (-38555713240578), (-738630181244087)],
    ![(-2008582952288), (-21367391302752), (-53245359507998), (-1020046738557212)],
    ![(-10801320436127), (-350699057980198), (-38052324465882), (-728986522480217)],
    ![(-3984655137881), (-42388931679742), (-46120804894048), (-1141566876027900)]]
  y0 := 186331642247803
  hy := 10437085884
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1a.progs 12) b6 = true := by decide +kernel
theorem b6_iii_4_0 : iiiRec (Cert.T1a.progs 12) b6 10 0 4 = true := by decide +kernel
theorem b6_iii_4_1 : iiiRec (Cert.T1a.progs 12) b6 10 1 4 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1a.progs 12) b6 11 0 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_0 b6_iii_4_1
theorem b6_iii_4_2 : iiiRec (Cert.T1a.progs 12) b6 10 2 4 = true := by decide +kernel
theorem b6_iii_4_3 : iiiRec (Cert.T1a.progs 12) b6 10 3 4 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1a.progs 12) b6 11 1 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_2 b6_iii_4_3
theorem b6_iii_1_0 : iiiRec (Cert.T1a.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1a.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 4 where
  v0 := ![27979038834974, 14820023433698, 24073932817538, 13957681423926]
  sl := ![(-408794495025227), (-233031146557512), (-351604557247598), (-222630517271741)]
  r := ![13799610720, 14950973211, 13598348935, 13731945097]
  C := ![![(-15644807886460), (-166622049190886), (-38511892816455), (-738749003186452)],
    ![(-2005512580993), (-21359330095220), (-53180965762383), (-1020136445453218)],
    ![(-10787094809573), (-350689298124511), (-38007320251781), (-729070110461950)],
    ![(-3979589880523), (-42383864707340), (-46063996975300), (-1141629305841981)]]
  y0 := 186355125691042
  hy := 13046357355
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
  v0 := ![27945288241175, 14800785817077, 24044904036877, 13939302768293]
  sl := ![(-408798302049709), (-232991375162287), (-351604464766540), (-222584065687204)]
  r := ![7763655085, 8427332435, 7651239766, 7731407707]
  C := ![![(-15623742976861), (-166587822062123), (-38468520370477), (-738866590254270)],
    ![(-2002475448774), (-21351351224747), (-53117241050395), (-1020225223134387)],
    ![(-10773020022026), (-350679642430069), (-37962781175522), (-729152834930820)],
    ![(-3974577624318), (-42378848079654), (-46007782126797), (-1141691092535799)]]
  y0 := 186378364515080
  hy := 10192466683
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1a.progs 12) b8 = true := by decide +kernel
theorem b8_iii_4_0 : iiiRec (Cert.T1a.progs 12) b8 10 0 4 = true := by decide +kernel
theorem b8_iii_4_1 : iiiRec (Cert.T1a.progs 12) b8 10 1 4 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1a.progs 12) b8 11 0 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_0 b8_iii_4_1
theorem b8_iii_4_2 : iiiRec (Cert.T1a.progs 12) b8 10 2 4 = true := by decide +kernel
theorem b8_iii_4_3 : iiiRec (Cert.T1a.progs 12) b8 10 3 4 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1a.progs 12) b8 11 1 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_2 b8_iii_4_3
theorem b8_iii_1_0 : iiiRec (Cert.T1a.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1a.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 4 where
  v0 := ![27911981426634, 14781804546040, 24016257221308, 13921169696597]
  sl := ![(-408802043595353), (-232952126844310), (-351604374354309), (-222538230264077)]
  r := ![13087437690, 14181782531, 12896305007, 13023468785]
  C := ![![(-15602960359693), (-166554048313666), (-38425710343696), (-738982632908231)],
    ![(-1999479504796), (-21343475748635), (-53054353132412), (-1020312837794157)],
    ![(-10759133018383), (-350670116218222), (-37918824576092), (-729234477941747)],
    ![(-3969631552121), (-42373895086432), (-45952308236681), (-1141752073263575)]]
  y0 := 186401297565116
  hy := 12740583353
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

theorem cover (y x : ℝ) (h1 : ((186173432409833 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((186414038148469 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((186195845881107 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 186184639145470 11206735637 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((186223862720199 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 186209854300653 14008419546 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((186245750875739 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 186234806797969 10944077770 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((186273111070163 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 186259430972951 13680097212 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((186294486222055 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 186283798646109 10687575946 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((186321205161919 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 186307845691987 13359469932 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((186342079333687 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 186331642247803 10437085884 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((186368172048397 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 186355125691042 13046357355 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((186388556981763 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 186378364515080 10192466683 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 186401297565116 12740583353 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0910
#print axioms Run.R_T1a_0910.cover
