import P_T1c
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1c_b_0440

def b0 : BoxData 6 where
  v0 := ![109626103269757, 77838329958825, 267369467954260, 210033337093095, 100097942784871, 77278176699762]
  sl := ![(-300180093043109), (-374851285419932), (-145727323408940), (-498475534116949), (-344199999135567), (-378580603187759)]
  r := ![60609154322, 54165597168, 72088720526, 73680319581, 52136945258, 50613328390]
  C := ![![168363986781, 434081052983568, (-284187628038243), 29093441573095, 483957930704700, (-373662085635563)],
    ![272952768204, 54794144458695, (-36365061313185), 3722839005767, 877805313980444, (-605783354249312)],
    ![188093537338109, 161476975614070, (-473259376312172), 48449484267502, 327970338292510, (-295385172317262)],
    ![381842286354, 47051263903318, (-31514606495314), 194480559830349, 821899682757178, (-847449551597153)],
    ![188246881238, 89220635204008, (-198932300068083), 20365507425444, 567208417154678, (-417789597421544)],
    ![260159673555, 76553708299993, (-50569281608231), 5176982720953, 573069252435048, (-577390735853698)]]
  y0 := 125743604344185
  hy := 42942677641
  x0 := 75846316244369
  hx := 284290
theorem b0_eq : eqOK (Cert.T1c.progs 12) b0 = true := by decide +kernel
theorem b0_cond : condOK (Cert.T1c.progs 12) b0 = true := by decide +kernel
theorem b0_iii_4_0 : iiiRec (Cert.T1c.progs 12) b0 10 0 4 = true := by decide +kernel
theorem b0_iii_4_1 : iiiRec (Cert.T1c.progs 12) b0 10 1 4 = true := by decide +kernel
theorem b0_iii_2_0 : iiiRec (Cert.T1c.progs 12) b0 11 0 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_0 b0_iii_4_1
theorem b0_iii_4_2 : iiiRec (Cert.T1c.progs 12) b0 10 2 4 = true := by decide +kernel
theorem b0_iii_4_3 : iiiRec (Cert.T1c.progs 12) b0 10 3 4 = true := by decide +kernel
theorem b0_iii_2_1 : iiiRec (Cert.T1c.progs 12) b0 11 1 2 = true := iiiRec_node _ _ _ _ _ b0_iii_4_2 b0_iii_4_3
theorem b0_iii_1_0 : iiiRec (Cert.T1c.progs 12) b0 12 0 1 = true := iiiRec_node _ _ _ _ _ b0_iii_2_0 b0_iii_2_1
theorem b0_ok : checkBox (Cert.T1c.progs 12) b0 = true :=
  checkBox_intro _ _ (by decide +kernel) b0_eq b0_cond b0_iii_1_0

def b1 : BoxData 6 where
  v0 := ![109544491229691, 77736490361383, 267329839725532, 209897869825425, 100004389170388, 77175321624792]
  sl := ![(-300453994882016), (-374650020424668), (-145921720327254), (-498512835982030), (-344319549931932), (-378394247783216)]
  r := ![25609951426, 23079196030, 30268221451, 31404482441, 22107861926, 21530262291]
  C := ![![151559615305, 434330421201329, (-284096055802019), 29003387426946, 484701266392234, (-373756546910062)],
    ![245666994343, 54853420252270, (-36322444658864), 3708161071652, 878582625081585, (-605831885432775)],
    ![188228161201980, 161870193526840, (-473670188442505), 48357024701414, 328442661222109, (-295352694303025)],
    ![343917749651, 47139167177638, (-31473839667265), 194598821967418, 823547694563990, (-848125077858880)],
    ![169444909963, 89317912229072, (-198773709865586), 20292822796317, 567934177306484, (-417862926821268)],
    ![234130382860, 76638155840681, (-50534459729080), 5159066745211, 573767426725245, (-577381799556148)]]
  y0 := 125820095988732
  hy := 33548966906
  x0 := 75846316244369
  hx := 284290
theorem b1_eq : eqOK (Cert.T1c.progs 12) b1 = true := by decide +kernel
theorem b1_cond : condOK (Cert.T1c.progs 12) b1 = true := by decide +kernel
theorem b1_iii_2_0 : iiiRec (Cert.T1c.progs 12) b1 11 0 2 = true := by decide +kernel
theorem b1_iii_2_1 : iiiRec (Cert.T1c.progs 12) b1 11 1 2 = true := by decide +kernel
theorem b1_iii_1_0 : iiiRec (Cert.T1c.progs 12) b1 12 0 1 = true := iiiRec_node _ _ _ _ _ b1_iii_2_0 b1_iii_2_1
theorem b1_ok : checkBox (Cert.T1c.progs 12) b1 = true :=
  checkBox_intro _ _ (by decide +kernel) b1_eq b1_cond b1_iii_1_0

def b2 : BoxData 6 where
  v0 := ![109463880112930, 77636044472926, 267290681074101, 209764175208249, 99912034781195, 77073869640682]
  sl := ![(-300723909654228), (-374450701368178), (-146113983036341), (-498548725932023), (-344436737246720), (-378209698305642)]
  r := ![56742089402, 50718031653, 67547534555, 69085972871, 48801927957, 47387078638]
  C := ![![135101996603, 434576959464933, (-284005893963868), 28914343233814, 485434163576369, (-373848517732117)],
    ![218953383526, 54912125674915, (-36280878955798), 3693718367288, 879348813840290, (-605878520980086)],
    ![188361417098398, 162259797117041, (-474076810770900), 48265264620056, 328907857545000, (-295318998710069)],
    ![306737530053, 47226249238456, (-31434220321866), 194715796816425, 825175174053025, (-848791089888747)],
    ![151033645564, 89414234130319, (-198617677979234), 20221058208480, 568649244043227, (-417933901359766)],
    ![208651488151, 76721777092291, (-50500595123853), 5141412808527, 574455230947735, (-577371552818619)]]
  y0 := 125895581164270
  hy := 41936208632
  x0 := 75846316244369
  hx := 284290
theorem b2_eq : eqOK (Cert.T1c.progs 12) b2 = true := by decide +kernel
theorem b2_cond : condOK (Cert.T1c.progs 12) b2 = true := by decide +kernel
theorem b2_iii_4_0 : iiiRec (Cert.T1c.progs 12) b2 10 0 4 = true := by decide +kernel
theorem b2_iii_4_1 : iiiRec (Cert.T1c.progs 12) b2 10 1 4 = true := by decide +kernel
theorem b2_iii_2_0 : iiiRec (Cert.T1c.progs 12) b2 11 0 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_0 b2_iii_4_1
theorem b2_iii_4_2 : iiiRec (Cert.T1c.progs 12) b2 10 2 4 = true := by decide +kernel
theorem b2_iii_4_3 : iiiRec (Cert.T1c.progs 12) b2 10 3 4 = true := by decide +kernel
theorem b2_iii_2_1 : iiiRec (Cert.T1c.progs 12) b2 11 1 2 = true := iiiRec_node _ _ _ _ _ b2_iii_4_2 b2_iii_4_3
theorem b2_iii_1_0 : iiiRec (Cert.T1c.progs 12) b2 12 0 1 = true := iiiRec_node _ _ _ _ _ b2_iii_2_0 b2_iii_2_1
theorem b2_ok : checkBox (Cert.T1c.progs 12) b2 = true :=
  checkBox_intro _ _ (by decide +kernel) b2_eq b2_cond b2_iii_1_0

def b3 : BoxData 6 where
  v0 := ![109384037487021, 77536697607296, 267251879511826, 209631863887879, 99820611581765, 76973523253047]
  sl := ![(-300990640553013), (-374252776190451), (-146304663204629), (-498583344881005), (-344551934725172), (-378026443880196)]
  r := ![24305266573, 21902804131, 28754974416, 29844907222, 20976182793, 20431876803]
  C := ![![118938567082, 434821371282137, (-283916871431224), 28826054854371, 486158778001765, (-373938308369727)],
    ![192726083969, 54970424960639, (-36240224742783), 3679466814015, 880106143153578, (-605923440868238)],
    ![188493679752718, 162646873864225, (-474480387447980), 48173951787195, 329367308946984, (-295284039636384)],
    ![270184439597, 47312753262748, (-31395611259083), 194831815933939, 826786824703850, (-849449550045714)],
    ![132954153507, 89509871054823, (-198463732019108), 20150005165057, 569355739164563, (-418002776333118)],
    ![183640914463, 76804806449443, (-50467570431121), 5123967963865, 575134708447615, (-577360015231551)]]
  y0 := 125970280035895
  hy := 32762662993
  x0 := 75846316244369
  hx := 284290
theorem b3_eq : eqOK (Cert.T1c.progs 12) b3 = true := by decide +kernel
theorem b3_cond : condOK (Cert.T1c.progs 12) b3 = true := by decide +kernel
theorem b3_iii_2_0 : iiiRec (Cert.T1c.progs 12) b3 11 0 2 = true := by decide +kernel
theorem b3_iii_2_1 : iiiRec (Cert.T1c.progs 12) b3 11 1 2 = true := by decide +kernel
theorem b3_iii_1_0 : iiiRec (Cert.T1c.progs 12) b3 12 0 1 = true := iiiRec_node _ _ _ _ _ b3_iii_2_0 b3_iii_2_1
theorem b3_ok : checkBox (Cert.T1c.progs 12) b3 = true :=
  checkBox_intro _ _ (by decide +kernel) b3_eq b3_cond b3_iii_1_0

def b4 : BoxData 6 where
  v0 := ![109305176074410, 77438709518291, 267213538832860, 209501284613859, 99730361446626, 76874544969703]
  sl := ![(-301253501085272), (-374056794088378), (-146493249920157), (-498616636888490), (-344664870083277), (-377844993246888)]
  r := ![53151230857, 47515865286, 63326497045, 64811558095, 45705656063, 44390825590]
  C := ![![103107418212, 435062998272461, (-283829214590928), 28738760087287, 486873220697793, (-374025723602250)],
    ![167046394376, 55028157855683, (-36200571271814), 3665442031057, 880852647687846, (-605966569771128)],
    ![188624587502958, 163030357239418, (-474879815591896), 48083341632962, 329819830908294, (-295247960402326)],
    ![234346145971, 47398441021487, (-31358092978481), 194946564632589, 828378363207050, (-850098744982063)],
    ![115248913547, 89604560772476, (-198312260266111), 20079851464091, 570051838955901, (-418069417615870)],
    ![159156930113, 76887016124055, (-50435454473816), 5106776721717, 575804107655802, (-577347265446272)]]
  y0 := 126043996027629
  hy := 40953328741
  x0 := 75846316244369
  hx := 284290
theorem b4_eq : eqOK (Cert.T1c.progs 12) b4 = true := by decide +kernel
theorem b4_cond : condOK (Cert.T1c.progs 12) b4 = true := by decide +kernel
theorem b4_iii_4_0 : iiiRec (Cert.T1c.progs 12) b4 10 0 4 = true := by decide +kernel
theorem b4_iii_4_1 : iiiRec (Cert.T1c.progs 12) b4 10 1 4 = true := by decide +kernel
theorem b4_iii_2_0 : iiiRec (Cert.T1c.progs 12) b4 11 0 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_0 b4_iii_4_1
theorem b4_iii_4_2 : iiiRec (Cert.T1c.progs 12) b4 10 2 4 = true := by decide +kernel
theorem b4_iii_4_3 : iiiRec (Cert.T1c.progs 12) b4 10 3 4 = true := by decide +kernel
theorem b4_iii_2_1 : iiiRec (Cert.T1c.progs 12) b4 11 1 2 = true := iiiRec_node _ _ _ _ _ b4_iii_4_2 b4_iii_4_3
theorem b4_iii_1_0 : iiiRec (Cert.T1c.progs 12) b4 12 0 1 = true := iiiRec_node _ _ _ _ _ b4_iii_2_0 b4_iii_2_1
theorem b4_ok : checkBox (Cert.T1c.progs 12) b4 = true :=
  checkBox_intro _ _ (by decide +kernel) b4_eq b4_cond b4_iii_1_0

def b5 : BoxData 6 where
  v0 := ![109227068411368, 77341792749106, 267175548862242, 209372057067915, 99641022395273, 76776644567442]
  sl := ![(-301513272918430), (-373862210975641), (-146680284056022), (-498648733303837), (-344775902743360), (-377664842888722)]
  r := ![23068835850, 20788231763, 27318817767, 28364481346, 19904168358, 19391261203]
  C := ![![87558031254, 435302530297125, (-283742660096606), 28652209693232, 487579593209172, (-374111058680122)],
    ![141831877944, 55085486040729, (-36161785571891), 3651601288064, 881590531952326, (-606008075473147)],
    ![188754508839297, 163411318598746, (-475276220186406), 47993184804679, 330266767633870, (-295210706249146)],
    ![199109780919, 47483552033442, (-31321535399532), 195060368428248, 829954390452002, (-850740587318959)],
    ![97861302805, 89698569102518, (-198162804471864), 20010393309182, 570739608624947, (-418134065737382)],
    ![135120753962, 76968636777641, (-50404135922831), 5089787596181, 576465416939166, (-577333313579487)]]
  y0 := 126116944144448
  hy := 31994788078
  x0 := 75846316244369
  hx := 284290
theorem b5_eq : eqOK (Cert.T1c.progs 12) b5 = true := by decide +kernel
theorem b5_cond : condOK (Cert.T1c.progs 12) b5 = true := by decide +kernel
theorem b5_iii_2_0 : iiiRec (Cert.T1c.progs 12) b5 11 0 2 = true := by decide +kernel
theorem b5_iii_2_1 : iiiRec (Cert.T1c.progs 12) b5 11 1 2 = true := by decide +kernel
theorem b5_iii_1_0 : iiiRec (Cert.T1c.progs 12) b5 12 0 1 = true := iiiRec_node _ _ _ _ _ b5_iii_2_0 b5_iii_2_1
theorem b5_ok : checkBox (Cert.T1c.progs 12) b5 = true :=
  checkBox_intro _ _ (by decide +kernel) b5_eq b5_cond b5_iii_1_0

def b6 : BoxData 6 where
  v0 := ![109149922523897, 77246200718579, 267138011187519, 209244521835622, 99552830738166, 76680078172827]
  sl := ![(-301769286952893), (-373669565553662), (-146865264238218), (-498679582897240), (-344884769617834), (-377486491753526)]
  r := ![49789191028, 44510896361, 59373335280, 60792429552, 42805105193, 41579207476]
  C := ![![72327093945, 435539322479852, (-283657428267605), 28566636697978, 488276054189434, (-374194128412462)],
    ![117141556551, 55142252095092, (-36123952865881), 3637979248127, 882317880821561, (-606047889713936)],
    ![188883088860354, 163788709206368, (-475668518998678), 47903733224576, 330706967016185, (-295172424663010)],
    ![164559942814, 47567852136568, (-31286014590548), 195172918904087, 831510719048361, (-851373406760164)],
    ![80832226275, 89791638524873, (-198015741920399), 19941814302089, 571417272480202, (-418196595615987)],
    ![111588471309, 77049444705633, (-50373680018030), 5073044005947, 577116931260292, (-577318242512313)]]
  y0 := 126188932417623
  hy := 39993485097
  x0 := 75846316244369
  hx := 284290
theorem b6_eq : eqOK (Cert.T1c.progs 12) b6 = true := by decide +kernel
theorem b6_cond : condOK (Cert.T1c.progs 12) b6 = true := by decide +kernel
theorem b6_iii_4_0 : iiiRec (Cert.T1c.progs 12) b6 10 0 4 = true := by decide +kernel
theorem b6_iii_4_1 : iiiRec (Cert.T1c.progs 12) b6 10 1 4 = true := by decide +kernel
theorem b6_iii_2_0 : iiiRec (Cert.T1c.progs 12) b6 11 0 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_0 b6_iii_4_1
theorem b6_iii_4_2 : iiiRec (Cert.T1c.progs 12) b6 10 2 4 = true := by decide +kernel
theorem b6_iii_4_3 : iiiRec (Cert.T1c.progs 12) b6 10 3 4 = true := by decide +kernel
theorem b6_iii_2_1 : iiiRec (Cert.T1c.progs 12) b6 11 1 2 = true := iiiRec_node _ _ _ _ _ b6_iii_4_2 b6_iii_4_3
theorem b6_iii_1_0 : iiiRec (Cert.T1c.progs 12) b6 12 0 1 = true := iiiRec_node _ _ _ _ _ b6_iii_2_0 b6_iii_2_1
theorem b6_ok : checkBox (Cert.T1c.progs 12) b6 = true :=
  checkBox_intro _ _ (by decide +kernel) b6_eq b6_cond b6_iii_1_0

def b7 : BoxData 6 where
  v0 := ![109073515824372, 77151653017901, 267100817906417, 209118307430341, 99465530421760, 76584562652399]
  sl := ![(-302022303994141), (-373478321818006), (-147048720779724), (-498709308017872), (-344991816548552), (-377309443790030)]
  r := ![21881768656, 19711429083, 25941514320, 26930186593, 18872947038, 18385707116]
  C := ![![57366045738, 435774051230332, (-283573263247117), 28481796687284, 488964652348515, (-374275213708283)],
    ![92896258163, 55198615152480, (-36086946360375), 3624534476671, 883036841980130, (-606086168729175)],
    ![189010689854477, 164163584327040, (-476057817959916), 47814740456369, 331141736789920, (-295133052611336)],
    ![130587908802, 47651577197669, (-31251407244379), 195284535595633, 833051849308511, (-851999067491346)],
    ![64107273800, 89884030550396, (-197870628024554), 19873915238862, 572086840716306, (-418257233749982)],
    ![88484448858, 77129666851397, (-50343981157526), 5056495874604, 577760585555318, (-577302053508368)]]
  y0 := 126260170812951
  hy := 31244910231
  x0 := 75846316244369
  hx := 284290
theorem b7_eq : eqOK (Cert.T1c.progs 12) b7 = true := by decide +kernel
theorem b7_cond : condOK (Cert.T1c.progs 12) b7 = true := by decide +kernel
theorem b7_iii_4_0 : iiiRec (Cert.T1c.progs 12) b7 10 0 4 = true := by decide +kernel
theorem b7_iii_4_1 : iiiRec (Cert.T1c.progs 12) b7 10 1 4 = true := by decide +kernel
theorem b7_iii_2_0 : iiiRec (Cert.T1c.progs 12) b7 11 0 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_0 b7_iii_4_1
theorem b7_iii_4_2 : iiiRec (Cert.T1c.progs 12) b7 10 2 4 = true := by decide +kernel
theorem b7_iii_4_3 : iiiRec (Cert.T1c.progs 12) b7 10 3 4 = true := by decide +kernel
theorem b7_iii_2_1 : iiiRec (Cert.T1c.progs 12) b7 11 1 2 = true := iiiRec_node _ _ _ _ _ b7_iii_4_2 b7_iii_4_3
theorem b7_iii_1_0 : iiiRec (Cert.T1c.progs 12) b7 12 0 1 = true := iiiRec_node _ _ _ _ _ b7_iii_2_0 b7_iii_2_1
theorem b7_ok : checkBox (Cert.T1c.progs 12) b7 = true :=
  checkBox_intro _ _ (by decide +kernel) b7_eq b7_cond b7_iii_1_0

def b8 : BoxData 6 where
  v0 := ![108998051738677, 77058396890241, 267064068442175, 208993746463558, 99379352317206, 76490347911084]
  sl := ![(-302271671854602), (-373289008086994), (-147230161695375), (-498737861856173), (-345096789276917), (-377134188260610)]
  r := ![46684579230, 41741492082, 55716316272, 57083676711, 40129295281, 38988400628]
  C := ![![42710228435, 436006084947678, (-283490379471045), 28397917992384, 489643592721305, (-374354138927398)],
    ![69152822769, 55254420599485, (-36050847439555), 3611300711702, 883745549159020, (-606122850913001)],
    ![189136963600060, 164534912893629, (-476443055238118), 47726454901003, 331569956330841, (-295092741333714)],
    ![97275327895, 47734497090108, (-31217785221544), 195394916261766, 834573687733927, (-852615941134446)],
    ![47725840949, 89975492321679, (-197727829422542), 19806875616839, 572746584316251, (-418315863617612)],
    ![65862680650, 77209083553532, (-50315101180159), 5040185560296, 578394719998621, (-577284833301062)]]
  y0 := 126330471860970
  hy := 39056137788
  x0 := 75846316244369
  hx := 284290
theorem b8_eq : eqOK (Cert.T1c.progs 12) b8 = true := by decide +kernel
theorem b8_cond : condOK (Cert.T1c.progs 12) b8 = true := by decide +kernel
theorem b8_iii_4_0 : iiiRec (Cert.T1c.progs 12) b8 10 0 4 = true := by decide +kernel
theorem b8_iii_4_1 : iiiRec (Cert.T1c.progs 12) b8 10 1 4 = true := by decide +kernel
theorem b8_iii_2_0 : iiiRec (Cert.T1c.progs 12) b8 11 0 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_0 b8_iii_4_1
theorem b8_iii_4_2 : iiiRec (Cert.T1c.progs 12) b8 10 2 4 = true := by decide +kernel
theorem b8_iii_4_3 : iiiRec (Cert.T1c.progs 12) b8 10 3 4 = true := by decide +kernel
theorem b8_iii_2_1 : iiiRec (Cert.T1c.progs 12) b8 11 1 2 = true := iiiRec_node _ _ _ _ _ b8_iii_4_2 b8_iii_4_3
theorem b8_iii_1_0 : iiiRec (Cert.T1c.progs 12) b8 12 0 1 = true := iiiRec_node _ _ _ _ _ b8_iii_2_0 b8_iii_2_1
theorem b8_ok : checkBox (Cert.T1c.progs 12) b8 = true :=
  checkBox_intro _ _ (by decide +kernel) b8_eq b8_cond b8_iii_1_0

def b9 : BoxData 6 where
  v0 := ![108923312463605, 76966158797994, 267027657125070, 208870476080607, 99294046171947, 76397157728266]
  sl := ![(-302518131116528), (-373101096525615), (-147410106963746), (-498765358293593), (-345200020673680), (-376960236667545)]
  r := ![20770949780, 18710392392, 24647722787, 25595603777, 17910584772, 17451175266]
  C := ![![28312956848, 436236086785727, (-283408528325519), 28314760949705, 490314872516760, (-374431171285360)],
    ![45835199959, 55309825031059, (-36015535190343), 3598237764458, 884446094739443, (-606158081565713)],
    ![189262266221044, 164903734121562, (-476825317837600), 47638633068345, 331992897890571, (-295051420081126)],
    ![64517455745, 47816844037554, (-31185031658266), 195504374520392, 836080636046609, (-853225844707891)],
    ![31635635771, 90066281063202, (-197586914726453), 19740500719313, 573398459996433, (-418372698388068)],
    ![43650542151, 77287918054571, (-50286939921485), 5024064346905, 579021217599622, (-577266574890186)]]
  y0 := 126400040606404
  hy := 30512607646
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1c.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1c.progs 12) b9 = true := by decide +kernel
theorem b9_iii_4_0 : iiiRec (Cert.T1c.progs 12) b9 10 0 4 = true := by decide +kernel
theorem b9_iii_4_1 : iiiRec (Cert.T1c.progs 12) b9 10 1 4 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1c.progs 12) b9 11 0 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_0 b9_iii_4_1
theorem b9_iii_4_2 : iiiRec (Cert.T1c.progs 12) b9 10 2 4 = true := by decide +kernel
theorem b9_iii_4_3 : iiiRec (Cert.T1c.progs 12) b9 10 3 4 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1c.progs 12) b9 11 1 2 = true := iiiRec_node _ _ _ _ _ b9_iii_4_2 b9_iii_4_3
theorem b9_iii_1_0 : iiiRec (Cert.T1c.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1c.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((125700661666544 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((126430553214050 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((125786547021826 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1c.box 12 b0 b0_ok y x (abs_sub_div_le 125743604344185 42942677641 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((125853644955638 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1c.box 12 b1 b1_ok y x (abs_sub_div_le 125820095988732 33548966906 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((125937517372902 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1c.box 12 b2 b2_ok y x (abs_sub_div_le 125895581164270 41936208632 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((126003042698888 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1c.box 12 b3 b3_ok y x (abs_sub_div_le 125970280035895 32762662993 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((126084949356370 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1c.box 12 b4 b4_ok y x (abs_sub_div_le 126043996027629 40953328741 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((126148938932526 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1c.box 12 b5 b5_ok y x (abs_sub_div_le 126116944144448 31994788078 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((126228925902720 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1c.box 12 b6 b6_ok y x (abs_sub_div_le 126188932417623 39993485097 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((126291415723182 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1c.box 12 b7 b7_ok y x (abs_sub_div_le 126260170812951 31244910231 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((126369527998758 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1c.box 12 b8 b8_ok y x (abs_sub_div_le 126330471860970 39056137788 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1c.box 12 b9 b9_ok y x (abs_sub_div_le 126400040606404 30512607646 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1c_b_0440
#print axioms Run.R_T1c_b_0440.cover
