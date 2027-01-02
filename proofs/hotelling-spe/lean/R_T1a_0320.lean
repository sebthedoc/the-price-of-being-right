import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0320

def b0 : BoxData 4 where
  v0 := ![60057931318621, 34826081990122, 51983659754775, 33461409271234]
  sl := ![(-397900339259548), (-271973010519651), (-352863828675637), (-270603546704542)]
  r := ![25994914428, 27947170767, 26062296038, 26438333966]
  C := ![![(-38213179401930), (-200607750470177), (-75800395861152), (-626928274510837)],
    ![(-5311731737952), (-27885001241163), (-113245248271759), (-936626349888912)],
    ![(-25587392995878), (-361208371378187), (-78840179818860), (-652069653917118)],
    ![(-8720781828039), (-45781493512045), (-100537570490405), (-1084750296367906)]]
  y0 := 164035204068102
  hy := 27189834837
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
  v0 := ![59971444390057, 34766982212763, 51906967625598, 33402610658502]
  sl := ![(-397949558442792), (-271861234146851), (-352854667351509), (-270459398258529)]
  r := ![59048787993, 63321188407, 59183648383, 60094787581]
  C := ![![(-38145139133211), (-200512347378633), (-75711284552595), (-627232374181056)],
    ![(-5302176763870), (-27871229029399), (-113084579869525), (-936852543633123)],
    ![(-25543056906190), (-361175637523283), (-78734307194478), (-652276694589515)],
    ![(-8708504896594), (-45776809277756), (-100387245208012), (-1084902205411825)]]
  y0 := 164096381196485
  hy := 33987293546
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
  v0 := ![59885847846888, 34708521968692, 51831076327878, 33344455363533]
  sl := ![(-397998164334024), (-271750669638771), (-352845648244232), (-270316842825718)]
  r := ![24685731372, 26545257295, 24747623078, 25105261500]
  C := ![![(-38077840264409), (-200417946658900), (-75623024948161), (-627533314514660)],
    ![(-5292720724169), (-27857573129443), (-112925559477872), (-937076382241374)],
    ![(-25499205257623), (-361143270110650), (-78629500488141), (-652481583403724)],
    ![(-8696349164145), (-45772145447436), (-100238489839994), (-1085052535953835)]]
  y0 := 164156921063113
  hy := 26552573082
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
  v0 := ![59801367335721, 34650854246452, 51756185496734, 33287095318769]
  sl := ![(-398046032526734), (-271641606080770), (-352836793290774), (-270176252103046)]
  r := ![55315608421, 59328362005, 55435947812, 56285313507]
  C := ![![(-38011458747505), (-200324796451349), (-75535852054158), (-627830303315542)],
    ![(-5283388550606), (-27844070468432), (-112768606507275), (-937297276757676)],
    ![(-25455952625223), (-361111353367103), (-78526036847826), (-652683781166457)],
    ![(-8684346876624), (-45767515315018), (-100091695717835), (-1085200892419483)]]
  y0 := 164216664352547
  hy := 33190716352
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
  v0 := ![59717756838136, 34593810013295, 51682076623947, 33230362141174]
  sl := ![(-398093306066834), (-271533723547029), (-352828074912570), (-270037212670604)]
  r := ![23416843530, 25177551023, 23473082576, 23806947622]
  C := ![![(-37945799844264), (-200232624790555), (-75449514299213), (-628124206556158)],
    ![(-5274153069526), (-27830682631346), (-112613264092292), (-937515871542299)],
    ![(-25413172050594), (-361079793274753), (-78423615814622), (-652883877601554)],
    ![(-8672463277999), (-45762906373836), (-99946434564220), (-1085347707538369)]]
  y0 := 164275785316049
  hy := 25930247150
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
  v0 := ![59635236754217, 34537538571971, 51608944658641, 33174404073924]
  sl := ![(-398139863896333), (-271427304170419), (-352819514352086), (-269900087153208)]
  r := ![51845747890, 55616828476, 51953160277, 52745667605]
  C := ![![(-37881035244158), (-200141673962369), (-75364241501261), (-628414250565934)],
    ![(-5265038627690), (-27817445791295), (-112459941918335), (-937731591422134)],
    ![(-25370975330903), (-361048671985023), (-78322508192798), (-653081346112904)],
    ![(-8660729884281), (-45758331724665), (-99803088520208), (-1085492594969589)]]
  y0 := 164334128372136
  hy := 32412808937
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
  v0 := ![59553566763875, 34481875001856, 51536576227087, 33119056875013]
  sl := ![(-398185845084808), (-271322035839682), (-352811084983692), (-269764472413630)]
  r := ![22240817268, 23918709701, 22292482635, 22610653562]
  C := ![![(-37816974976995), (-200051678427447), (-75279787502962), (-628701281068576)],
    ![(-5256018682102), (-27804322261105), (-112308193664714), (-937945065648927)],
    ![(-25329238627251), (-361017897847964), (-78222420331100), (-653276762617220)],
    ![(-8649112710292), (-45753778975043), (-99661239370195), (-1085635977308143)]]
  y0 := 164391863688054
  hy := 25322506981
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
  v0 := ![59472962141568, 34426965010972, 51465161702616, 33064465190855]
  sl := ![(-398231131824481), (-271218193907313), (-352802807380723), (-269630722234970)]
  r := ![48618440550, 52164380568, 48714340935, 49454445412]
  C := ![![(-37753786576028), (-199962874755976), (-75196377040440), (-628984542486561)],
    ![(-5247117008118), (-27791347472161), (-112158419514675), (-938155732509748)],
    ![(-25288071028418), (-360987550993158), (-78123616831552), (-653469612821407)],
    ![(-8637642557907), (-45749261031486), (-99521260281020), (-1085777477231188)]]
  y0 := 164448839328761
  hy := 31653133726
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
  v0 := ![59393188135415, 34372647687317, 51394492724885, 33010468814119]
  sl := ![(-398275859329965), (-271115473875908), (-352794655831821), (-269498443490954)]
  r := ![21125826598, 22725066236, 21173313166, 21476682285]
  C := ![![(-37691284717927), (-199875003681940), (-75113769266423), (-629264860767961)],
    ![(-5238307679275), (-27778484456495), (-112010183453124), (-938364206504159)],
    ![(-25247351734824), (-360957542074686), (-78025810702399), (-653660459160321)],
    ![(-8626286197054), (-45744765621573), (-99382742862032), (-1085917507438830)]]
  y0 := 164505221473210
  hy := 24729010723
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
  v0 := ![59314455012418, 34319065232900, 51324755199028, 32957208884505]
  sl := ![(-398319912948594), (-271014144485169), (-352786650265498), (-269367981347075)]
  r := ![45615084395, 48951186021, 45700734322, 46392522482]
  C := ![![(-37629632883230), (-199788296195397), (-75032183939998), (-629541498005897)],
    ![(-5229613912816), (-27765767916034), (-111863876379067), (-938569939064293)],
    ![(-25207187194523), (-360927949252337), (-77929260481908), (-653848799356614)],
    ![(-8615073730952), (-45740305456759), (-99246051516949), (-1086055699415863)]]
  y0 := 164560861747336
  hy := 30911263403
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

theorem cover (y x : ℝ) (h1 : ((164008014233265 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((164591773010739 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((164062393902939 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 164035204068102 27189834837 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((164130368490031 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 164096381196485 33987293546 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((164183473636195 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 164156921063113 26552573082 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((164249855068899 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 164216664352547 33190716352 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((164301715563199 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 164275785316049 25930247150 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((164366541181073 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 164334128372136 32412808937 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((164417186195035 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 164391863688054 25322506981 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((164480492462487 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 164448839328761 31653133726 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((164529950483933 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 164505221473210 24729010723 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 164560861747336 30911263403 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0320
#print axioms Run.R_T1a_0320.cover
