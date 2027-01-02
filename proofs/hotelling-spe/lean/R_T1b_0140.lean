import P_T1b
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1b_0140

def b0 : BoxData 5 where
  v0 := ![99304207394781, 66229085200897, 194042925007981, 88837783535234, 65498901251446]
  sl := ![(-338560050178255), (-342831833040012), (-489495697744742), (-351648018447428), (-349845422446158)]
  r := ![35703704871, 27273702325, 45028505573, 28661941780, 28286714923]
  C := ![![468715812459704, (-294757732994569), 16605668183792, (-115119232977391), (-537301148432014)],
    ![60022506434053, (-37745895177527), 2126477918833, (-184397822265566), (-807526502326826)],
    ![54189950463337, (-34078020252484), 210389857422547, (-282389090846717), (-1686274794719264)],
    ![101559243475148, (-199543104941899), 11241593410849, (-127422341447977), (-579228064952096)],
    ![86162566822836, (-54184395300032), 3052568222556, (-173065187588272), (-1015652422824717)]]
  y0 := 134846892804529
  hy := 35068947813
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
  v0 := ![99209253041220, 66133017974973, 193905717301975, 88739198352831, 65400863304720]
  sl := ![(-338893307654233), (-342561395118004), (-489414939166136), (-351709577320184), (-349607956420489)]
  r := ![80077617262, 60906566477, 101520241530, 64251889483, 63407884433]
  C := ![![469036916448713, (-294869503713140), 16482669809472, (-115010829588278), (-537331031452328)],
    ![60076655171944, (-37768399190032), 2111184931783, (-184225745897327), (-807969010644230)],
    ![54260301906881, (-34111831571272), 210541677819851, (-282361109214314), (-1688416717718818)],
    ![101691539770167, (-199578736745406), 11156088972721, (-127294800971023), (-579336191240113)],
    ![86264127654778, (-54231681170010), 3031452499094, (-172873047252674), (-1015868949589405)]]
  y0 := 134925797937108
  hy := 43836184766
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
  v0 := ![99115195848836, 66038026046944, 193769961109626, 88641623106254, 65303912076135]
  sl := ![(-339222950588342), (-342294011877745), (-489335162727814), (-351770532414069), (-349373266935064)]
  r := ![33878820818, 25899039552, 42811475456, 27196045818, 26848503267]
  C := ![![469354941113995, (-294980115018304), 16360708277943, (-114903274740478), (-537359109484571)],
    ![60130408373215, (-37790749013806), 2096017286391, (-184055395588175), (-808407061701872)],
    ![54330116521573, (-34145382559420), 210692177437114, (-282333339278617), (-1690540720204960)],
    ![101822900992776, (-199614241568277), 11071357722600, (-127168371018126), (-579442196146011)],
    ![86364952668680, (-54278631031968), 3010497327879, (-172682761786878), (-1016082342682706)]]
  y0 := 135003881141222
  hy := 34247019348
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
  v0 := ![99022286622085, 65944356697406, 193636012859786, 88545315162405, 65208300306281]
  sl := ![(-339548114579937), (-342030378151352), (-489256573207527), (-351830721658804), (-349141960542427)]
  r := ![74955173543, 57067392733, 95211688677, 60142807636, 59375831303]
  C := ![![469669038745332, (-295089274520361), 16240113356941, (-114796862038386), (-537385359444244)],
    ![60183617956239, (-37812882467535), 2081015986174, (-183887222641659), (-808839499945674)],
    ![54399203231036, (-34178581281012), 210840951932190, (-282305857852931), (-1692641075075166)],
    ![101952965324897, (-199649516733144), 10987626672216, (-127043392809455), (-579545835099328)],
    ![86464764435113, (-54325115142551), 2989759724334, (-172494837719316), (-1016292070336360)]]
  y0 := 135080936934755
  hy := 42808774185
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
  v0 := ![98930257588882, 65851734087416, 193503481065446, 88449994200859, 65113746788997]
  sl := ![(-339869751120201), (-341769716406018), (-489178936342371), (-351890318988316), (-348913351797715)]
  r := ![32149966678, 24595539368, 40705596650, 25807457317, 25485546413]
  C := ![![469980114955018, (-295197299374076), 16120541931878, (-114691291419695), (-537409907700522)],
    ![60236432664863, (-37834860839373), 2066138348627, (-183720739469733), (-809267583818257)],
    ![54467756362887, (-34211521018987), 210988427082154, (-282278588396143), (-1694723772988732)],
    ![102082096361505, (-199684656110974), 10904655560247, (-126919510112642), (-579647444064603)],
    ![86563842265805, (-54371263053874), 2969181045381, (-172308732561773), (-1016498773459978)]]
  y0 := 135157190063771
  hy := 33444354831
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
  v0 := ![98839354061666, 65760399393571, 193372713711949, 88355911629952, 65020498073650]
  sl := ![(-340187016894927), (-341512704225680), (-489102451528900), (-351949165998639), (-348688031785339)]
  r := ![70208871925, 53508164612, 89356255478, 56336293426, 55639865040]
  C := ![![470287340942426, (-295303904157486), 16002317062333, (-114586850721922), (-537432738298763)],
    ![60288707255655, (-37856623130713), 2051424575558, (-183556386998254), (-809690183914560)],
    ![54535588538692, (-34244111650400), 211134206815389, (-282251606152494), (-1696783200495024)],
    ![102209938944172, (-199719558470068), 10822666592592, (-126797056976132), (-579746788520555)],
    ![86661913953366, (-54416947479184), 2948817251877, (-172124941518841), (-1016701936618652)]]
  y0 := 135232439862140
  hy := 41805443538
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
  v0 := ![98749313966934, 65670083714325, 193243328630606, 88262793594213, 64928279962021]
  sl := ![(-340500840371011), (-341258583820082), (-489026890886852), (-352007432800397), (-348465333042848)]
  r := ![30507522255, 23353862618, 38696378570, 24487621630, 24188415651]
  C := ![![470591602884249, (-295409398728506), 15885102136965, (-114483245102756), (-537453965514818)],
    ![60340588103744, (-37878229746135), 2036832784856, (-183393688587773), (-810108529909922)],
    ![54602890795871, (-34276444883387), 211278708480912, (-282224835792807), (-1698825233771531)],
    ![102336850959923, (-199754317065614), 10741424418264, (-126675684076721), (-579844190416945)],
    ![86759254342875, (-54462295974853), 2928610727681, (-171942933842927), (-1016902180327557)]]
  y0 := 135306905808441
  hy := 32660502763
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
  v0 := ![98660377235562, 65581022279941, 193115665565495, 88170885679696, 64837332970185]
  sl := ![(-340810398802473), (-341008015977245), (-488952448586818), (-352064964580516), (-348245831610820)]
  r := ![65798551370, 50196628937, 83902126221, 52799104586, 52166274542]
  C := ![![470892090499658, (-295513504471044), 15769213614941, (-114380756712100), (-537473580059426)],
    ![60391932770436, (-37899620857582), 2022402388338, (-183233075016836), (-810521517960248)],
    ![54669479406136, (-34308432383675), 211421544132930, (-282198351012514), (-1700844371186080)],
    ![102462483841082, (-199788832125782), 10661146526317, (-126555718416552), (-579939424849337)],
    ![86855596390336, (-54507183684049), 2908616391664, (-171763193651610), (-1017099004930196)]]
  y0 := 135380391939657
  hy := 40825628453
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
  v0 := ![98572287386246, 65492952940849, 192989351440684, 88079920349067, 64747389723102]
  sl := ![(-341116598179578), (-340760262111269), (-488878902938516), (-352121927701318), (-348028877495281)]
  r := ![28955542020, 22181662906, 36796292773, 23241375718, 22964157097]
  C := ![![471189670882808, (-295616524095013), 15654321308789, (-114279095898129), (-537491684791696)],
    ![60442885256253, (-37920855973456), 2008092292980, (-183074080369821), (-810930349647801)],
    ![54735542129320, (-34340164287578), 211563122829813, (-282172077705464), (-1702846376144717)],
    ![102587189763295, (-199823196222253), 10581602392453, (-126436817498012), (-580032800354280)],
    ![86951210472465, (-54551736156621), 2888777643139, (-171585201716565), (-1017293011257187)]]
  y0 := 135453112590338
  hy := 31895022228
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
  v0 := ![98485279077027, 65406105134252, 192864717956275, 87990137499338, 64658684857157]
  sl := ![(-341418635818666), (-340515966653472), (-488806443036687), (-352178170866205), (-347815032104227)]
  r := ![61698028427, 47113762106, 78818968845, 49510245981, 48934734216]
  C := ![![471483551888916, (-295718185631585), 15540735184898, (-114178539203406), (-537508276647298)],
    ![60493305892763, (-37941876423462), 1993941132351, (-182917125503787), (-811333946115196)],
    ![54800898838620, (-34371554024762), 211703064608422, (-282146088039213), (-1704825857012550)],
    ![102710626678122, (-199857311054469), 10503004876855, (-126319301401703), (-580124101230839)],
    ![87045834648143, (-54595830937917), 2869148371763, (-171409431301177), (-1017483714895989)]]
  y0 := 135524876390351
  hy := 39868777785
  x0 := 75846316244369
  hx := 284290
theorem b9_eq : eqOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_cond : condOK (Cert.T1b.progs 12) b9 = true := by decide +kernel
theorem b9_iii_2_0 : iiiRec (Cert.T1b.progs 12) b9 11 0 2 = true := by decide +kernel
theorem b9_iii_2_1 : iiiRec (Cert.T1b.progs 12) b9 11 1 2 = true := by decide +kernel
theorem b9_iii_1_0 : iiiRec (Cert.T1b.progs 12) b9 12 0 1 = true := iiiRec_node _ _ _ _ _ b9_iii_2_0 b9_iii_2_1
theorem b9_ok : checkBox (Cert.T1b.progs 12) b9 = true :=
  checkBox_intro _ _ (by decide +kernel) b9_eq b9_cond b9_iii_1_0

theorem cover (y x : ℝ) (h1 : ((134811823856716 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((135564745168136 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((134881961752342 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1b.box 12 b0 b0_ok y x (abs_sub_div_le 134846892804529 35068947813 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((134969634121874 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1b.box 12 b1 b1_ok y x (abs_sub_div_le 134925797937108 43836184766 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((135038128160570 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1b.box 12 b2 b2_ok y x (abs_sub_div_le 135003881141222 34247019348 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((135123745708940 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1b.box 12 b3 b3_ok y x (abs_sub_div_le 135080936934755 42808774185 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((135190634418602 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1b.box 12 b4 b4_ok y x (abs_sub_div_le 135157190063771 33444354831 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((135274245305678 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1b.box 12 b5 b5_ok y x (abs_sub_div_le 135232439862140 41805443538 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((135339566311204 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1b.box 12 b6 b6_ok y x (abs_sub_div_le 135306905808441 32660502763 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((135421217568110 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1b.box 12 b7 b7_ok y x (abs_sub_div_le 135380391939657 40825628453 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((135485007612566 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1b.box 12 b8 b8_ok y x (abs_sub_div_le 135453112590338 31895022228 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1b.box 12 b9 b9_ok y x (abs_sub_div_le 135524876390351 39868777785 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1b_0140
#print axioms Run.R_T1b_0140.cover
