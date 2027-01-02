import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0000

def b0 : BoxData 5 where
  v0 := ![108773517090915, 76781657135417, 208623694361037, 99123204681643, 76210739781222]
  sl := ![(-303011293122264), (-372722257711755), (-498816645938949), (-345404052380443), (-376609616407511)]
  r := ![20314725, 30229397, 42574853, 21695057, 28904415]
  C := ![![436697928255171, (-283247536123138), 28147821763951, (-124810910915305), (-526121641836621)],
    ![55420899882804, (-35946663187188), 3572212073760, (-201994441092520), (-761330879089700)],
    ![47981993936958, (-31121699191981), 195724206748431, (-284701297773702), (-1482515413481562)],
    ![90248598263960, (-197307978791170), 19607548562063, (-139438604283520), (-562360898582782)],
    ![77446137870907, (-50232497831703), 4991871827299, (-192331962446808), (-988111405107564)]]
  y0 := 126539302822845
  hy := 62499999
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
  v0 := ![108773365706216, 76781470923379, 208623445152108, 99123032117632, 76210551627046]
  sl := ![(-303011897808759), (-372721727261763), (-498816474513602), (-345404154470892), (-376609133711964)]
  r := ![20354901, 30260070, 42621583, 21727815, 28936537]
  C := ![![436698435890629, (-283247722982670), 28147649995464, (-124810777650897), (-526121957546300)],
    ![55420957007486, (-35946682167239), 3572189804342, (-201994154380799), (-761331661166721)],
    ![47982077608820, (-31121737816528), 195724435149947, (-284701272067308), (-1482518544154350)],
    ![90248744187029, (-197307989101818), 19607416999030, (-139438427464287), (-562361272972934)],
    ![77446249966813, (-50232545284729), 4991842787532, (-192331654674248), (-988111946896602)]]
  y0 := 126539443447842
  hy := 78124998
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
  v0 := ![108773176474919, 76781238158706, 208623133641071, 99122816412548, 76210316434667]
  sl := ![(-303012653666909), (-372721064200459), (-498816260232550), (-345404282084069), (-376608530343924)]
  r := ![20417252, 30307375, 42693707, 21778547, 28986137]
  C := ![![436699070436772, (-283247956557626), 28147435283746, (-124810611068839), (-526122352177786)],
    ![55421028414437, (-35946705892941), 3572161967494, (-201993795990502), (-761332638762715)],
    ![47982182199724, (-31121786097814), 195724720652696, (-284701239933552), (-1482522457508566)],
    ![90248926593108, (-197308001991536), 19607252544793, (-139438206438841), (-562361740956540)],
    ![77446390088487, (-50232604602040), 4991806487692, (-192331269957567), (-988112624129474)]]
  y0 := 126539619229087
  hy := 97656247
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
  v0 := ![108772939935134, 76780947203448, 208622744252464, 99122546781082, 76210022444725]
  sl := ![(-303013598489650), (-372720235375679), (-498815992382219), (-345404441600722), (-376607776136048)]
  r := ![20514188, 30380535, 42805316, 21857285, 29062918]
  C := ![![436699863622295, (-283248248527171), 28147166892364, (-124810402838848), (-526122845458377)],
    ![55421117674839, (-35946735551064), 3572127171316, (-201993348001621), (-761333860757270)],
    ![47982312940034, (-31121846450362), 195725077532468, (-284701199765164), (-1482527349222022)],
    ![90249154604211, (-197308018105884), 19607046976303, (-139437930154841), (-562362325929668)],
    ![77446565243378, (-50232678750285), 4991761112688, (-192330789060185), (-988113470665214)]]
  y0 := 126539838955642
  hy := 122070308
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
  v0 := ![108772644259367, 76780583510287, 208622257517001, 99122209741576, 76209654958127]
  sl := ![(-303014779518164), (-372719199347589), (-498815657570842), (-345404640996824), (-376606833379597)]
  r := ![20665035, 30493902, 42978341, 21979643, 29181990]
  C := ![![436700855108648, (-283248613490429), 28146831400424, (-124810142547580), (-526123462045418)],
    ![55421229253021, (-35946772625274), 3572083675909, (-201992788013941), (-761335388249785)],
    ![47982476368048, (-31121921892517), 195725523634272, (-284701149552814), (-1482533463896196)],
    ![90249439623567, (-197308038252255), 19606790014604, (-139437584796411), (-562363057136116)],
    ![77446784191366, (-50232771438103), 4991704393611, (-192330187936060), (-988114528826534)]]
  y0 := 126540113613835
  hy := 152587885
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
  v0 := ![108772274663038, 76780128895257, 208621649098132, 99121788441920, 76209195601172]
  sl := ![(-303016255803948), (-372717904316982), (-498815239059022), (-345404890242398), (-376605654939331)]
  r := ![20900023, 30669978, 43247170, 22170071, 29367026]
  C := ![![436702094473546, (-283249069696576), 28146412031262, (-124809817177587), (-526124232757820)],
    ![55421368729933, (-35946818970467), 3572029306362, (-201992088026871), (-761337297614376)],
    ![47982680657169, (-31122016197507), 195726081264793, (-284701086784464), (-1482541107289483)],
    ![90249795906321, (-197308063440588), 19606468810783, (-139437153093015), (-562363971128609)],
    ![77447057883187, (-50232887301800), 4991633494263, (-192329436527158), (-988115851515132)]]
  y0 := 126540456936576
  hy := 190734856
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
  v0 := ![108771812665095, 76779560628692, 208620888575264, 99121261816922, 76208621407001]
  sl := ![(-303018101161399), (-372716285535761), (-498814715922999), (-345405201800063), (-376604181897278)]
  r := ![21266237, 30943636, 43665106, 22466576, 29654752]
  C := ![![436703643690537, (-283249639957503), 28145887813186, (-124809410455865), (-526125196114886)],
    ![55421543082615, (-35946876905758), 3571961343978, (-201991213039174), (-761339684318469)],
    ![47982936024984, (-31122134082334), 195726778308047, (-284701008319475), (-1482550661610114)],
    ![90250241273137, (-197308094934396), 19606067303352, (-139436613455395), (-562365113594905)],
    ![77447400008643, (-50233032137552), 4991544869296, (-192328497260178), (-988117504855486)]]
  y0 := 126540886090002
  hy := 238418570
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
  v0 := ![108771235163710, 76778850298957, 208619937922802, 99120603535008, 76207903667446]
  sl := ![(-303020407858558), (-372714262070234), (-498814062008831), (-345405591248234), (-376602340607648)]
  r := ![21837278, 31369432, 44315557, 22928597, 30102616]
  C := ![![436705580228757, (-283250352788728), 28145232530244, (-124808902039291), (-526126400258973)],
    ![55421761033685, (-35946949330807), 3571876390294, (-201990119298524), (-761342667696015)],
    ![47983255244774, (-31122281443975), 195727649620087, (-284700910231127), (-1482562604634374)],
    ![90250798002552, (-197308134314765), 19605565414917, (-139435938895286), (-562366541639773)],
    ![77447827682151, (-50233213191823), 4991434086861, (-192327323167305), (-988119571499066)]]
  y0 := 126541422531784
  hy := 298023212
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
  v0 := ![108770513280798, 76777962392212, 208618749608977, 99119780681573, 76207006497937]
  sl := ![(-303023291230547), (-372711732755509), (-498813244625280), (-345406078060153), (-376600039015823)]
  r := ![22728043, 32032458, 45328608, 23648891, 30800232]
  C := ![![436708000928068, (-283251243835676), 28144413410398, (-124808266496038), (-526127905357447)],
    ![55422033488491, (-35947039871393), 3571770197089, (-201988752113291), (-761346396913932)],
    ![47983654285167, (-31122465654787), 195728738772597, (-284700787609579), (-1482577533607635)],
    ![90251493946972, (-197308183560710), 19604938047894, (-139435095674705), (-562368326636480)],
    ![77448362300109, (-50233439524630), 4991295606905, (-192325855536924), (-988122154753752)]]
  y0 := 126542093084011
  hy := 372529015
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
  v0 := ![108769798910738, 76777083740428, 208617573675340, 99118966398386, 76206118679343]
  sl := ![(-303026144567998), (-372709229806610), (-498812435766158), (-345406559802977), (-376597761421023)]
  r := ![21770015, 31324273, 44246010, 22875915, 30054120]
  C := ![![436710396440782, (-283252125609541), 28143602805365, (-124807637548380), (-526129394688517)],
    ![55422303122690, (-35947129478991), 3571665108859, (-201987399159266), (-761350087281436)],
    ![47984049186014, (-31122647956320), 195729816593395, (-284700666253185), (-1482592307281788)],
    ![90252182677683, (-197308232316083), 19604317208857, (-139434261215312), (-562370092974522)],
    ![77448891377651, (-50233663516176), 4991158567355, (-192324403178730), (-988124711045076)]]
  y0 := 126542756651318
  hy := 291038292
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((126539240322846 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((126543047689610 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((126539365322844 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 126539302822845 62499999 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((126539521572840 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 126539443447842 78124998 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((126539716885334 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 126539619229087 97656247 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((126539961025950 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 126539838955642 122070308 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((126540266201720 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 126540113613835 152587885 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((126540647671432 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 126540456936576 190734856 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((126541124508572 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 126540886090002 238418570 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((126541720554996 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 126541422531784 298023212 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((126542465613026 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 126542093084011 372529015 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 126542756651318 291038292 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0000
#print axioms Run.R_T1b_0000.cover
