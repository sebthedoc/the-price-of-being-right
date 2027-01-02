import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0250

def b0 : BoxData 5 where
  v0 := ![90060831590172, 57593143396402, 181347877181254, 79574921665749, 56637103493989]
  sl := ![(-368688677711066), (-318598003143911), (-482547618972615), (-357476623216558), (-328970049219501)]
  r := ![92037658223, 72287235345, 130321933622, 73936339753, 74004955020]
  C := ![![499593064031565, (-305035312865083), 4114871363711, (-103888775910189), (-533337380909268)],
    ![65711911547393, (-40121560808048), 541232620203, (-168162359281637), (-849835307950638)],
    ![61539276886592, (-37573885488143), 225822454708101, (-279567920264041), (-1907776276847877)],
    ![115753122094023, (-203842494662398), 2749798494198, (-114695955608094), (-584872848876182)],
    ![96928691845749, (-59181513858854), 798347949788, (-154600585321864), (-1031828742128698)]]
  y0 := 142200532175310
  hy := 38974905226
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
  v0 := ![89969863255153, 57514590340190, 181228867278164, 79486745505760, 56555987998802]
  sl := ![(-368960833671157), (-318377815195595), (-482487126861682), (-357531575360650), (-328784237716927)]
  r := ![30486685835, 24163889923, 42904400683, 24507323383, 24550660408]
  C := ![![499891601055880, (-305129394203048), 3987564404565, (-103772914677175), (-533233102421486)],
    ![65770920387858, (-40145985753180), 524645303982, (-168008059017369), (-850249542713922)],
    ![61615658182928, (-37609650602386), 225982172421067, (-279540648150726), (-1910108557734940)],
    ![115904386566216, (-203891642282680), 2664545175263, (-114568809306292), (-584882718368030)],
    ![97041789852930, (-59233446786585), 774088594718, (-154421689652552), (-1031941192517237)]]
  y0 := 142269956225243
  hy := 30449144707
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
  v0 := ![89880026101200, 57437124100235, 181111437911535, 79399716274044, 56475984718462]
  sl := ![(-369229115223622), (-318160666793647), (-482427513580401), (-357585780509998), (-328601059107183)]
  r := ![68535020566, 54126922061, 97140650876, 55098999796, 55224423466]
  C := ![![500186297175718, (-305222153043588), 3861772868842, (-103658418138383), (-533128944499213)],
    ![65829233484065, (-40170113597008), 508245726204, (-167855786723550), (-850658694002276)],
    ![61691150420079, (-37644985201059), 226140081405212, (-279513751622567), (-1912415216636634)],
    ![116053963863138, (-203940283628600), 2580320747782, (-114443228123670), (-584891651672195)],
    ![97153588783046, (-59284765919638), 750090706986, (-154245078861033), (-1032051392686805)]]
  y0 := 142338466800833
  hy := 38061430883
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
  v0 := ![89791060503256, 57360516814121, 180995246041571, 79313580611712, 56396858674631]
  sl := ![(-369494313264173), (-317945919103594), (-482368601983660), (-357639396879088), (-328419971876507)]
  r := ![28919146700, 22941580663, 40784117641, 23249470065, 23296281140]
  C := ![![500478007666940, (-305313862101486), 3737135931872, (-103544958597473), (-533024647271918)],
    ![65887017630036, (-40194013536679), 491987134813, (-167705098793972), (-851063945068456)],
    ![61765969335937, (-37679990639962), 226296632956009, (-279487152459474), (-1914702821507819)],
    ![116202279142483, (-203988555146611), 2496882892516, (-114318850154822), (-584899703247570)],
    ![97264407429036, (-59335617993696), 726286282967, (-154070240677040), (-1032159690481264)]]
  y0 := 142406263724592
  hy := 29735492876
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
  v0 := ![89703202917890, 57284968210885, 180880596913436, 79228565655807, 56318816501813]
  sl := ![(-369755738186809), (-317734131924326), (-482310543925738), (-357692283515413), (-328241445534803)]
  r := ![64128249983, 50705627513, 91083902442, 51564027463, 51698196583]
  C := ![![500765960776425, (-305404282189224), 3613987483303, (-103432840699940), (-532920528050528)],
    ![65944117579977, (-40217621546977), 475913369116, (-167556392263285), (-851464219489282)],
    ![61839913718842, (-37714573152424), 226451406011304, (-279460920845346), (-1916965195741250)],
    ![116348931288874, (-204036324540050), 2414454433124, (-114196006947113), (-584906879604212)],
    ![97373947086314, (-59385866339075), 702739909526, (-153897637955128), (-1032265826706775)]]
  y0 := 142473168583563
  hy := 37169366095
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
  v0 := ![89616199377095, 57210256113401, 180767155623203, 79144423900139, 56241629021654]
  sl := ![(-370014160670640), (-317524682351149), (-482253166976917), (-357744594841018), (-328064952520889)]
  r := ![27434700448, 21782780146, 38770528613, 22058196407, 22107882982]
  C := ![![501050992413519, (-305493679175024), 3491974094238, (-103321743346216), (-532816325100073)],
    ![66000696781927, (-40241005393291), 459978578735, (-167409233861029), (-851860674855006)],
    ![61913195028818, (-37748832005555), 226604843059799, (-279434980418215), (-1919208783915920)],
    ![116494337476037, (-204083726004071), 2332798132473, (-114074344328239), (-584913228783777)],
    ![97482520347970, (-59435654748245), 679384814820, (-153726769947145), (-1032370136208996)]]
  y0 := 142539376516919
  hy := 29038567261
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
  v0 := ![89530281060534, 57136575353102, 180655220203759, 79061377212907, 56165497845078]
  sl := ![(-370268908722031), (-317318116524777), (-482196619126948), (-357796193388027), (-327890950627046)]
  r := ![60038751346, 47525958968, 85448522988, 48282901901, 48423596916]
  C := ![![501332348690551, (-305581819928575), 3371422445758, (-103211964634847), (-532712353552825)],
    ![66056603347029, (-40264102489713), 444225703361, (-167264011272294), (-852252258118741)],
    ![61985616330215, (-37782675498711), 226756531569104, (-279409399551567), (-1921427530947063)],
    ![116638104776866, (-204130629814750), 2252131973640, (-113954186455390), (-584918760514864)],
    ![97589834796443, (-59484849524509), 656284319913, (-153558088897252), (-1032472369170678)]]
  y0 := 142604713293256
  hy := 36298209076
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
  v0 := ![89445199545400, 57063709288406, 180544463691606, 78979183807448, 56090199443529]
  sl := ![(-370520733327253), (-317113827046333), (-482140732520369), (-357847229869231), (-327718925851423)]
  r := ![26028827511, 20684123386, 36858222818, 20929885830, 20981916788]
  C := ![![501610846555985, (-305668963640887), 3251986385867, (-103103189966986), (-532608350212727)],
    ![66111997423197, (-40286979189798), 428609781943, (-167120301329501), (-852640101753223)],
    ![62057384864426, (-37816200841773), 226906905360355, (-279384103708409), (-1923627759779959)],
    ![116780642471108, (-204177167918259), 2172223710468, (-113835186750960), (-584923516806932)],
    ![97696196902882, (-59533591556073), 633372871541, (-153391105337696), (-1032572847955556)]]
  y0 := 142669369478172
  hy := 28357975840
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
  v0 := ![89361180845331, 56991847978102, 180435177079164, 78898060403991, 56015930530652]
  sl := ![(-370768979637269), (-316912346746034), (-482085651389435), (-357897570216565), (-327549324580337)]
  r := ![56241164176, 44568989351, 80202038771, 45235389805, 45380721725]
  C := ![![501885749585846, (-305754883080448), 3133985524388, (-102995711016624), (-532504627839862)],
    ![66166730414979, (-40309574317545), 413172869498, (-166978482587033), (-853023175606612)],
    ![62128307893848, (-37849318359298), 227055560285552, (-279359159496885), (-1925803534948997)],
    ![116921565686295, (-204223213130039), 2093286580562, (-113717662134571), (-584927510375052)],
    ![97801320425886, (-59581750062850), 610712543111, (-153226261137772), (-1032671331754925)]]
  y0 := 142733174923812
  hy := 35447469800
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
  v0 := ![89277981972479, 56920780170719, 180327041152755, 78817770805160, 55942473081726]
  sl := ![(-371014379456429), (-316713083319522), (-482031212316781), (-357947361515573), (-327381645990740)]
  r := ![24697257791, 19642425013, 35042061122, 19861121326, 19915026355]
  C := ![![502157856167196, (-305839830926858), 3017080867339, (-102889219588598), (-532400922155264)],
    ![66220959216916, (-40331952835111), 397870881868, (-166838141751881), (-853402587566669)],
    ![62198588501327, (-37882123235769), 227202921636480, (-279334494171402), (-1927961059504986)],
    ![117061275900936, (-204268895152325), 2015093238473, (-113601273485610), (-584930777562017)],
    ![97905505794424, (-59629463068692), 588238986430, (-153063077872358), (-1032768130945859)]]
  y0 := 142796315729393
  hy := 27693335781
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((142161557270084 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((142824009065174 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((142239507080536 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 142200532175310 38974905226 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((142300405369950 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 142269956225243 30449144707 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((142376528231716 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 142338466800833 38061430883 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((142435999217468 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 142406263724592 29735492876 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((142510337949658 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 142473168583563 37169366095 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((142568415084180 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 142539376516919 29038567261 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((142641011502332 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 142604713293256 36298209076 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((142697727454012 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 142669369478172 28357975840 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((142768622393612 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 142733174923812 35447469800 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 142796315729393 27693335781 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0250
#print axioms Run.R_T1b_0250.cover
