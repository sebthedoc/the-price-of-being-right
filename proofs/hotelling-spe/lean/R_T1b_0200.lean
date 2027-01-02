import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0200

def b0 : BoxData 5 where
  v0 := ![94181601877137, 61275086266673, 186852365156118, 83626207256843, 60428198502298]
  sl := ![(-355848911700320), (-328917180244654), (-485434735427386), (-354928517401591), (-337756758911960)]
  r := ![22310017146, 17373875820, 29787918268, 17905326532, 17815462011]
  C := ![![485944323971532, (-300618399819356), 9801562299583, (-109043876646291), (-536769212606572)],
    ![63088236581081, (-39028102177279), 1272498207545, (-175266957576359), (-831089939911568)],
    ![58151789988476, (-35974281806800), 218762839566922, (-280829466670291), (-1805500191810307)],
    ![109120484043538, (-201739954041768), 6577663672761, (-120429414509989), (-583528229505451)],
    ![91933524029994, (-56872582969547), 1854311530662, (-162766197061032), (-1025805437374461)]]
  y0 := 138999176157693
  hy := 27545078783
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
  v0 := ![94103221567463, 61202686151363, 186745486316382, 83548052061283, 60353848894597]
  sl := ![(-356102259375375), (-328714191997066), (-485376931606656), (-354977905028951), (-337582427740845)]
  r := ![37772117572, 29410100166, 50562457657, 30317141548, 30179023242]
  C := ![![486205998232632, (-300705097863551), 9694999101174, (-108947746069674), (-536728139433538)],
    ![63137074675284, (-39048552029516), 1258959956176, (-175129760042381), (-831447071244115)],
    ![58214757403683, (-36004233567274), 218894152591466, (-280805223086689), (-1807387970649645)],
    ![109242402768598, (-201777468158671), 6505484563894, (-120321007757216), (-583570702817230)],
    ![92025950721545, (-56915530903154), 1835007204299, (-162609804107902), (-1025937329396968)]]
  y0 := 139061152584954
  hy := 34431348478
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
  v0 := ![94025602822591, 61131084188648, 186639733318736, 83470700276753, 60280311530718]
  sl := ![(-356352804202829), (-328513448106512), (-485319807522315), (-355026782922105), (-337410082582826)]
  r := ![21180910088, 16506040855, 28329189572, 16999736111, 16918315457]
  C := ![![486465059694554, (-300790856607100), 9589405024568, (-108852467608658), (-536686517669278)],
    ![63185485479855, (-39068820923243), 1245539016349, (-174993972865363), (-831800676544092)],
    ![58277174489629, (-36033916282463), 219024294804663, (-280781215941489), (-1809259467202802)],
    ![109363307954700, (-201814720899317), 6433982470257, (-120213622854362), (-583612098369806)],
    ![92117587698480, (-56958105336081), 1815860853155, (-162454969720379), (-1026067264051363)]]
  y0 := 139122483424430
  hy := 26899490998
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
  v0 := ![93948951875653, 61060467224130, 186535384001980, 83394355837628, 60207778560379]
  sl := ![(-356599891410583), (-328315471982589), (-485263510580928), (-355075021919092), (-337240170658159)]
  r := ![35797427812, 27891982622, 47999745281, 28733160900, 28608647693]
  C := ![![486720821851138, (-300875451066724), 9485063123382, (-108758297640821), (-536644490698573)],
    ![63233338401232, (-39088854143463), 1232271518520, (-174859954360706), (-832149820084261)],
    ![58338873030400, (-36063250121472), 219152917384221, (-280757509496419), (-1811109648251574)],
    ![109482872123699, (-201851609348222), 6363348187551, (-120107546576539), (-583652329413622)],
    ![92208187309715, (-57000191286948), 1796924310324, (-162302104132926), (-1026194919393150)]]
  y0 := 139183007279175
  hy := 33624363747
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
  v0 := ![93873047090601, 60990627746583, 186432133566112, 83318796441638, 60136037090811]
  sl := ![(-356844246181466), (-328119681448488), (-485207873733493), (-355122762207128), (-337072190220296)]
  r := ![20110685346, 15682770548, 26943350132, 16141380827, 16067702870]
  C := ![![486974026048303, (-300959128685748), 9381674121932, (-108664967009679), (-536601969098980)],
    ![63280769898148, (-39108708786084), 1219119562057, (-174727314585634), (-832495515053569)],
    ![58400029115969, (-36092318969433), 219280389247697, (-280734035646141), (-1812943803791096)],
    ![109601434910697, (-201888236334871), 6293378275703, (-120002473609014), (-583691535009106)],
    ![92298007461363, (-57041908642263), 1778143764941, (-162150764189664), (-1026320687335461)]]
  y0 := 139242900677098
  hy := 26269034176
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
  v0 := ![93798090096040, 60921748039330, 186330253287055, 83244221289112, 60065274612554]
  sl := ![(-357085229926736), (-327926587127572), (-485153040622141), (-355169877671001), (-336906577321149)]
  r := ![33929804566, 26454890251, 45570462155, 27235043931, 27122917108]
  C := ![![487224001483097, (-301041669977476), 9279515016310, (-108572726672903), (-536559097121839)],
    ![63327652131853, (-39128331312691), 1206118535040, (-174596403498443), (-832836846642613)],
    ![58460478052992, (-36121044708765), 219406368843242, (-280710857153868), (-1814757002950178)],
    ![109718675455356, (-201924500844850), 6224259378746, (-119898684413465), (-583729633168322)],
    ![92386805619106, (-57083144842619), 1759570028245, (-162001350774541), (-1026444256028286)]]
  y0 := 139302006003994
  hy := 32836292720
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
  v0 := ![93704322719488, 60835705403671, 186202919117689, 83150988435192, 59976870391771]
  sl := ![(-357386240189824), (-327685386498172), (-485084599098483), (-355228776134467), (-336699780444673)]
  r := ![96429539742, 74548184941, 130436084208, 77332318581, 76945572345]
  C := ![![487536613391920, (-301144796459239), 9151634139286, (-108457234365440), (-536504235268198)],
    ![63386359016417, (-39152899823231), 1189836314249, (-174432741932405), (-833263772252456)],
    ![58536175151044, (-36157006606585), 219564102632875, (-280681865895244), (-1817027956155202)],
    ![109865557967183, (-201969997918406), 6137763460614, (-119768810494956), (-583776429140788)],
    ![92498026068797, (-57134784277170), 1736296454329, (-161814493901001), (-1026597955531260)]]
  y0 := 139375887662614
  hy := 41045365900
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
  v0 := ![93611454338883, 60750621346312, 186076929016553, 83058711537339, 59889440452030]
  sl := ![(-357683872896007), (-327446880879900), (-485016979439708), (-355287064970493), (-336495376989636)]
  r := ![32187323070, 25117254297, 43320494772, 25837599758, 25738352588]
  C := ![![487846123644686, (-301246792920593), 9024886623406, (-108342735834085), (-536448552713431)],
    ![63444567705124, (-39177256153258), 1173689822791, (-174270760855290), (-833686539108548)],
    ![58611232034297, (-36192653428392), 219720478005217, (-280653157635633), (-1819280144313120)],
    ![110011273000325, (-202015202600992), 6052062104969, (-119640139753629), (-583821832984311)],
    ![92608330979421, (-57185988271987), 1713203502014, (-161629485361666), (-1026749220206460)]]
  y0 := 139448999720623
  hy := 32066692109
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
  v0 := ![93519732151444, 60666717526741, 185952613885078, 82967633965984, 59803212925983]
  sl := ![(-357977351233888), (-327211690997370), (-484950355430841), (-355344589997843), (-336293895859622)]
  r := ![72127142986, 56069783593, 97693399991, 57890769703, 57686448120]
  C := ![![488151710952296, (-301347391933546), 8899613384286, (-108229540423118), (-536392244141264)],
    ![63502120473373, (-39201334252357), 1157722709182, (-174110887928922), (-834104027367934)],
    ![58685445552339, (-36227888922392), 219875074462348, (-280624809479593), (-1821507487309959)],
    ![110155423864470, (-202059988991093), 5967384588649, (-119513016745061), (-583865756759383)],
    ![92717420827938, (-57236617892412), 1690354004387, (-161446815967626), (-1026897680387466)]]
  y0 := 139521149777868
  hy := 40083365136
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
  v0 := ![93428891377795, 60583747030421, 185829610501461, 82877490603298, 59717934415611]
  sl := ![(-358267537567286), (-326979124128790), (-484884528692821), (-355401518250220), (-336094740617754)]
  r := ![30537003282, 23849040601, 41183547936, 24514058638, 24426493137]
  C := ![![488454260029520, (-301446887920090), 8775456238603, (-108117325809379), (-536335192485946)],
    ![63559180763740, (-39225202455644), 1141889538070, (-173952658197532), (-834517447442213)],
    ![58759026668901, (-36262813483259), 220028334076832, (-280596740228612), (-1823716330759936)],
    ![110298418075745, (-202104480948661), 5883487603497, (-119387076482400), (-583908359462062)],
    ![92825604776289, (-57286816737808), 1667683341500, (-161265956771560), (-1027043796915917)]]
  y0 := 139592548272016
  hy := 31315129012
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((138971631078910 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((139623863401028 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((139026721236476 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 138999176157693 27545078783 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((139095583933432 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 139061152584954 34431348478 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((139149382915428 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 139122483424430 26899490998 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((139216631642922 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 139183007279175 33624363747 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((139269169711274 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 139242900677098 26269034176 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((139334842296714 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 139302006003994 32836292720 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((139416933028514 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 139375887662614 41045365900 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((139481066412732 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 139448999720623 32066692109 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((139561233143004 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 139521149777868 40083365136 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 139592548272016 31315129012 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0200
#print axioms Run.R_T1b_0200.cover
