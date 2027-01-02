import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0040

def b0 : BoxData 5 where
  v0 := ![108115694353278, 75978448631720, 207546241586047, 98376094828896, 75398903965101]
  sl := ![(-305627771185233), (-370435021071286), (-498079145839180), (-345846588702740), (-374530405305292)]
  r := ![18081027412, 13460855761, 20781158680, 14605134861, 14179783012]
  C := ![![438906363156709, (-284059565044075), 27397226348643, (-124224047893426), (-527450084286618)],
    ![55675311189237, (-36032981081346), 3475340598191, (-200749675491719), (-764712965627329)],
    ![48351151514162, (-31292795505881), 196718164051814, (-284585049141658), (-1496149920725042)],
    ![90894857666380, (-197361910847076), 19035334871540, (-138664280402815), (-563953543225786)],
    ![77943018247250, (-50444608964649), 4865325938448, (-190993842444382), (-990432712876965)]]
  y0 := 127147744396494
  hy := 28025967910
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
  v0 := ![108047194633939, 75895487070282, 207434666151964, 98298610174717, 75315022487984]
  sl := ![(-305898953581609), (-370198872829788), (-498003195123592), (-345892552134505), (-374315980322333)]
  r := ![30170790730, 22453901725, 34734082378, 24367168993, 23664745822]
  C := ![![439136611538376, (-284144118950555), 27318586569172, (-124162055786701), (-527583442267466)],
    ![55702501055833, (-36042401544260), 3465239648050, (-200620189870726), (-765063299912921)],
    ![48390223785820, (-31310979640877), 196821837608676, (-284572433599993), (-1497573281205966)],
    ![90963534926843, (-197368560794114), 18975687879802, (-138582976980726), (-564115479165742)],
    ![77995866995302, (-50467363291635), 4852104763218, (-190854425986536), (-990670666961772)]]
  y0 := 127210802824291
  hy := 35032459887
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1b.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1b.progs 12) b1 = true := by decide +kernel
theorem b1_iii_4_0 : iiiRec (Cert.T1b.progs 12) b1 10 0 4 = true := by decide +kernel
theorem b1_iii_4_1 : iiiRec (Cert.T1b.progs 12) b1 10 1 4 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1b.progs 12) b1 11 0 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_0 b1_iii_4_1
theorem b1_iii_4_2 : iiiRec (Cert.T1b.progs 12) b1 10 2 4 = true := by decide +kernel
theorem b1_iii_4_3 : iiiRec (Cert.T1b.progs 12) b1 10 3 4 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1b.progs 12) b1 11 1 2 = true := iiiRec_node _ _ _ _ _ b1_iii_4_2 b1_iii_4_3
theorem b1_iii_1_0 : iiiRec (Cert.T1b.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1b.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 5 where
  v0 := ![107961484551315, 75791859483621, 207295220770132, 98201739873055, 75210238157279]
  sl := ![(-306237932332996), (-369903925030198), (-497908384962019), (-345950034141555), (-374048230610021)]
  r := ![51215368078, 38097774461, 59078534131, 41355719020, 40176695735]
  C := ![![439424780058467, (-284249913007217), 27220062312804, (-124084258028262), (-527748990829835)],
    ![55736703768524, (-36054300796154), 3452596709470, (-200458208477016), (-765501173870815)],
    ![48439277905326, (-31333828121594), 196951605407709, (-284556516410803), (-1499355230633336)],
    ![91049828974012, (-197377151562728), 18901037850185, (-138481072139953), (-564317071046904)],
    ![78062283291619, (-50496008058160), 4835549363408, (-190679963384683), (-990967413291965)]]
  y0 := 127289625859036
  hy := 43790574858
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1b.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1b.progs 12) b2 = true := by decide +kernel
theorem b2_iii_4_0 : iiiRec (Cert.T1b.progs 12) b2 10 0 4 = true := by decide +kernel
theorem b2_iii_4_1 : iiiRec (Cert.T1b.progs 12) b2 10 1 4 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1b.progs 12) b2 11 0 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_0 b2_iii_4_1
theorem b2_iii_4_2 : iiiRec (Cert.T1b.progs 12) b2 10 2 4 = true := by decide +kernel
theorem b2_iii_4_3 : iiiRec (Cert.T1b.progs 12) b2 10 3 4 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1b.progs 12) b2 11 1 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_2 b2_iii_4_3
theorem b2_iii_1_0 : iiiRec (Cert.T1b.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1b.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 5 where
  v0 := ![107876573833962, 75689392624695, 207157254061660, 98105862786399, 75106619099163]
  sl := ![(-306573380032936), (-369612309373771), (-497814702852174), (-346006948151818), (-373783578120388)]
  r := ![28645877817, 21329596682, 33030036612, 23131223837, 22471414881]
  C := ![![439710337412724, (-284354715328434), 27122318634280, (-124006934633618), (-527911555762832)],
    ![55770785160810, (-36066210840888), 3440066964347, (-200297779044254), (-765934440035825)],
    ![48488054568827, (-31356567677887), 197080214262032, (-284540604096212), (-1501121634853017)],
    ![91135713135354, (-197385956728407), 18827065364950, (-138379928215514), (-564515656391299)],
    ![78128395858939, (-50524574642154), 4819134476892, (-190507108701245), (-991260305918903)]]
  y0 := 127367627820501
  hy := 34211386607
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1b.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1b.progs 12) b3 = true := by decide +kernel
theorem b3_iii_4_0 : iiiRec (Cert.T1b.progs 12) b3 10 0 4 = true := by decide +kernel
theorem b3_iii_4_1 : iiiRec (Cert.T1b.progs 12) b3 10 1 4 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1b.progs 12) b3 11 0 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_0 b3_iii_4_1
theorem b3_iii_4_2 : iiiRec (Cert.T1b.progs 12) b3 10 2 4 = true := by decide +kernel
theorem b3_iii_4_3 : iiiRec (Cert.T1b.progs 12) b3 10 3 4 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1b.progs 12) b3 11 1 2 = true := iiiRec_node _ _ _ _ _ b3_iii_4_2 b3_iii_4_3
theorem b3_iii_1_0 : iiiRec (Cert.T1b.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1b.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 5 where
  v0 := ![107792689230854, 75588353203276, 207021128136702, 98011231774173, 75004435307388]
  sl := ![(-306904413033935), (-369324784080713), (-497722390553408), (-346063143770517), (-373522708666715)]
  r := ![48541724066, 36128130698, 56081362528, 39189935013, 38084839778]
  C := ![![439992517259812, (-284458245262906), 27025621306677, (-123930301422487), (-528070751164455)],
    ![55804646598710, (-36078095027266), 3427683851358, (-200139329248099), (-766361961351393)],
    ![48536416848284, (-31379133567990), 197207319392891, (-284524744934395), (-1502867749406454)],
    ![91220943678484, (-197394941807481), 18753968408306, (-138279822840444), (-564710743687039)],
    ![78194016400052, (-50552979477339), 4802904123999, (-190336324877114), (-991548599958214)]]
  y0 := 127444603440366
  hy := 42764233258
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T1b.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T1b.progs 12) b4 = true := by decide +kernel
theorem b4_iii_4_0 : iiiRec (Cert.T1b.progs 12) b4 10 0 4 = true := by decide +kernel
theorem b4_iii_4_1 : iiiRec (Cert.T1b.progs 12) b4 10 1 4 = true := by decide +kernel
theorem b4_iii_2_0 : iiiRec (Cert.T1b.progs 12) b4 11 0 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_0 b4_iii_4_1
theorem b4_iii_4_2 : iiiRec (Cert.T1b.progs 12) b4 10 2 4 = true := by decide +kernel
theorem b4_iii_4_3 : iiiRec (Cert.T1b.progs 12) b4 10 3 4 = true := by decide +kernel
theorem b4_iii_2_1 : iiiRec (Cert.T1b.progs 12) b4 11 1 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_2 b4_iii_4_3
theorem b4_iii_1_0 : iiiRec (Cert.T1b.progs 12) b4 12 0 1 = true := iiiRec_node _ _ _ _ _ b4_iii_2_0 b4_iii_2_1
theorem b4_ok : checkBox (Cert.T1b.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 5 where
  v0 := ![107709589307143, 75488443648080, 206886445023679, 97917571368907, 74903386119903]
  sl := ![(-307231996009346), (-369040501541235), (-497631174139787), (-346118784264052), (-373264850951894)]
  r := ![27201256112, 20264375600, 31413073336, 21960919050, 21341248863]
  C := ![![440272128119098, (-284560800065607), 26929696672126, (-123854146930891), (-528227082472154)],
    ![55838378122304, (-36089982849313), 3415411718023, (-199982402283262), (-766784987744156)],
    ![48584497431366, (-31401586829759), 197333285307184, (-284508898902209), (-1504598572736680)],
    ![91305751875641, (-197404121966013), 18681537039348, (-138180475216954), (-564902932392006)],
    ![78259322329100, (-50581297230191), 4786811786366, (-190167121646361), (-991833161640181)]]
  y0 := 127520777230856
  hy := 33409557232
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
  v0 := ![107627495894132, 75389924081717, 206753558239543, 97825128571644, 74803734899623]
  sl := ![(-307555266111322), (-368760201096676), (-497541289079181), (-346173722560373), (-373010673367821)]
  r := ![46012768948, 34263852953, 53240515185, 37141959102, 36105879780]
  C := ![![440548420079598, (-284662105308833), 26834805336163, (-123778683290773), (-528380178486110)],
    ![55871882491216, (-36101838010550), 3403283321606, (-199827416287718), (-767202408841881)],
    ![48632161646116, (-31423863731941), 197457774437691, (-284493113743864), (-1506309457608761)],
    ![91389897688118, (-197413462310054), 18609965053413, (-138082157641188), (-565091746473795)],
    ![78324128189127, (-50609445433415), 4770900625861, (-189999951904966), (-992113266895759)]]
  y0 := 127595948734628
  hy := 41761946540
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1b.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1b.progs 12) b6 = true := by decide +kernel
theorem b6_iii_4_0 : iiiRec (Cert.T1b.progs 12) b6 10 0 4 = true := by decide +kernel
theorem b6_iii_4_1 : iiiRec (Cert.T1b.progs 12) b6 10 1 4 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1b.progs 12) b6 11 0 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_0 b6_iii_4_1
theorem b6_iii_4_2 : iiiRec (Cert.T1b.progs 12) b6 10 2 4 = true := by decide +kernel
theorem b6_iii_4_3 : iiiRec (Cert.T1b.progs 12) b6 10 3 4 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1b.progs 12) b6 11 1 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_2 b6_iii_4_3
theorem b6_iii_1_0 : iiiRec (Cert.T1b.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1b.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 5 where
  v0 := ![107546172632113, 75292504421756, 206622079306904, 97733634272740, 74705188500036]
  sl := ![(-307875165471167), (-368483056620250), (-497452468719296), (-346228118233626), (-372759424586885)]
  r := ![25831679275, 19253910406, 29876988290, 20851763560, 20269690553]
  C := ![![440822185249514, (-284762452058485), 26740678535250, (-123703701852187), (-528530525179881)],
    ![55905249164717, (-36113690208388), 3391263748445, (-199673924247628), (-767615444858758)],
    ![48679540558449, (-31446024720054), 197581143913173, (-284477349302373), (-1508005303249648)],
    ![91473610066435, (-197422979604092), 18539046826230, (-137984593936046), (-565277765765821)],
    ![78388609718277, (-50637498437601), 4755125044614, (-189834335504009), (-992389756984049)]]
  y0 := 127670337201902
  hy := 32626520734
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
  v0 := ![107465836531533, 75196438373997, 206492353356070, 97643329749111, 74608003823150]
  sl := ![(-308190851557243), (-368209789069812), (-497364942413092), (-346281827465970), (-372511756050983)]
  r := ![43620402830, 32499129918, 50547652200, 35205146180, 34233519653]
  C := ![![441092689841021, (-284861571986890), 26647571779302, (-123629411079183), (-528677765462472)],
    ![55938382309622, (-36125503519149), 3379385086502, (-199522334960583), (-768023011469145)],
    ![48726501745898, (-31468007075250), 197703063245602, (-284461652768377), (-1509681557943202)],
    ![91556652675035, (-197432638613258), 18468972042554, (-137888051127174), (-565460529173909)],
    ![78452584309772, (-50665374891999), 4739527359703, (-189670715489324), (-992661928014367)]]
  y0 := 127743746873553
  hy := 40783150917
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1b.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1b.progs 12) b8 = true := by decide +kernel
theorem b8_iii_4_0 : iiiRec (Cert.T1b.progs 12) b8 10 0 4 = true := by decide +kernel
theorem b8_iii_4_1 : iiiRec (Cert.T1b.progs 12) b8 10 1 4 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1b.progs 12) b8 11 0 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_0 b8_iii_4_1
theorem b8_iii_4_2 : iiiRec (Cert.T1b.progs 12) b8 10 2 4 = true := by decide +kernel
theorem b8_iii_4_3 : iiiRec (Cert.T1b.progs 12) b8 10 3 4 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1b.progs 12) b8 11 1 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_2 b8_iii_4_3
theorem b8_iii_1_0 : iiiRec (Cert.T1b.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1b.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 5 where
  v0 := ![107365300627383, 75076455987601, 206330227991567, 97530429390152, 74486613752376]
  sl := ![(-308585452248143), (-367868526277706), (-497255709875306), (-346349005477815), (-372202553889287)]
  r := ![124956416280, 92151256603, 145297194137, 100644686123, 97643215780]
  C := ![![441431296335626, (-284985601290091), 26530883007111, (-123536134838672), (-528860236529239)],
    ![55980084972034, (-36140432969881), 3364512433645, (-199332686004307), (-768532423200697)],
    ![48785490127397, (-31495642365188), 197855704914042, (-284441838150066), (-1511780693910333)],
    ![91661058413318, (-197445084517103), 18381252996429, (-137767006553525), (-565687853136162)],
    ![78533028804721, (-50700488662292), 4719988402970, (-189465936004364), (-993001189076899)]]
  y0 := 127835508963116
  hy := 50978938646
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_4_0 : iiiRec (Cert.T1b.progs 12) b9 10 0 4 = true := by decide +kernel
theorem b9_iii_4_1 : iiiRec (Cert.T1b.progs 12) b9 10 1 4 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_0 b9_iii_4_1
theorem b9_iii_4_2 : iiiRec (Cert.T1b.progs 12) b9 10 2 4 = true := by decide +kernel
theorem b9_iii_4_3 : iiiRec (Cert.T1b.progs 12) b9 10 3 4 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_2 b9_iii_4_3
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((127119718428584 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((127886487901762 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((127175770364404 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 127147744396494 28025967910 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((127245835284178 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 127210802824291 35032459887 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((127333416433894 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 127289625859036 43790574858 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((127401839207108 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 127367627820501 34211386607 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((127487367673624 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 127444603440366 42764233258 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((127554186788088 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 127520777230856 33409557232 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((127637710681168 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 127595948734628 41761946540 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((127702963722636 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 127670337201902 32626520734 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((127784530024470 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 127743746873553 40783150917 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 127835508963116 50978938646 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0040
#print axioms Run.R_T1b_0040.cover
