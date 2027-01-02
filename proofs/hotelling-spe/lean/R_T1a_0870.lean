import P_T1a
open IA Cert
set_option maxRecDepth 100000
namespace Run.R_T1a_0870

def b0 : BoxData 4 where
  v0 := ![29681441976224, 15794892646643, 25538551543824, 14889938484161]
  sl := ![(-408582025993729), (-235037548490168), (-351610447564597), (-224980853175830)]
  r := ![9011205957, 9780129936, 8887574850, 8985885816]
  C := ![![(-16714380737481), (-168352886081170), (-40689159420986), (-732819970322949)],
    ![(-2160345260940), (-21759726867743), (-56393813852200), (-1015663965086806)],
    ![(-11500653259279), (-351179691371324), (-40249718083731), (-724905543180477)],
    ![(-4232759297622), (-42633780756445), (-48901924461165), (-1138521124694402)]]
  y0 := 185182642843141
  hy := 11255331176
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
  v0 := ![29644681347774, 15773748107899, 25506916919613, 14869699093814]
  sl := ![(-408587038006916), (-234994214529477), (-351610293030525), (-224929947185237)]
  r := ![15229964010, 16496434843, 15018717262, 15172353930]
  C := ![![(-16691138886481), (-168315420710399), (-40642362713146), (-732947956360445)],
    ![(-2156968404082), (-21751124765139), (-56324468137402), (-1015760429721405)],
    ![(-11485169795933), (-351169032328162), (-40201383918209), (-724995305850720)],
    ![(-4227285739079), (-42628449890406), (-48840593502621), (-1138588070333512)]]
  y0 := 185207967338287
  hy := 14069163970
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
  v0 := ![29608303199447, 15752827662847, 25475611836368, 14849675038904]
  sl := ![(-408591979417352), (-234951331943494), (-351610141374861), (-224879577698925)]
  r := ![8564167497, 9297470098, 8446504350, 8540954387]
  C := ![![(-16668145218983), (-168278349082631), (-40596043402668), (-733074612462801)],
    ![(-2153628119606), (-21742610215114), (-56255842609590), (-1015855895382232)],
    ![(-11469850722519), (-351158487235272), (-40153548876415), (-725084141565615)],
    ![(-4221869407303), (-42623171598858), (-48779902888255), (-1138654326704504)]]
  y0 := 185233028036608
  hy := 10991534351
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
  v0 := ![29572403280454, 15732186229772, 25444718675298, 14829918854581]
  sl := ![(-408596837871658), (-234909013576374), (-351609992946510), (-224829877041151)]
  r := ![14444242431, 15648353682, 14243586032, 14389996298]
  C := ![![(-16645460030521), (-168241768634600), (-40550323742228), (-733199605211046)],
    ![(-2150333149802), (-21734205700113), (-56188117941777), (-1015950110641439)],
    ![(-11454736242445), (-351148083739470), (-40106338996123), (-725171816268284)],
    ![(-4216524549792), (-42617959878997), (-48720012279133), (-1138719719169169)]]
  y0 := 185257758988897
  hy := 13739417938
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
  v0 := ![29536876899492, 15711763471910, 25414147330776, 14810372762392]
  sl := ![(-408601628176559), (-234867135995157), (-351609847263711), (-224780700029883)]
  r := ![8140278607, 8839780158, 8028289727, 8119106965]
  C := ![![(-16623016946446), (-168205572555622), (-40505070734585), (-733323299056313)],
    ![(-2147073837379), (-21725886780908), (-56121096681333), (-1016043350095261)],
    ![(-11439782164263), (-351137791396056), (-40059616734452), (-725258585403654)],
    ![(-4211235571434), (-42612799634488), (-48660746944283), (-1138784438181944)]]
  y0 := 185282232327098
  hy := 10733920263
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
  v0 := ![29501817563333, 15691613004120, 25383978253158, 14791088047141]
  sl := ![(-408606338346131), (-234825809399982), (-351609704662477), (-224732175862447)]
  r := ![13700829383, 14845899282, 13510222985, 13649853717]
  C := ![![(-16600874823250), (-168169855983680), (-40460403809304), (-733445368380173)],
    ![(-2143858713635), (-21717675421322), (-56054955275550), (-1016135368183236)],
    ![(-11425027735995), (-351127637191544), (-40013505193372), (-725344220365541)],
    ![(-4206016384733), (-42607704546684), (-48602262796294), (-1138848313162682)]]
  y0 := 185306383647689
  hy := 13417400328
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
  v0 := ![29467123031454, 15671675927761, 25354123448763, 14772008312777]
  sl := ![(-408610982725061), (-234784913251254), (-351609564680789), (-224684162799135)]
  r := ![7738310088, 8405735468, 7631715991, 7719114392]
  C := ![![(-16578968879877), (-168134514632948), (-40416193022956), (-733566169112132)],
    ![(-2140678356214), (-21709547741784), (-55989500885776), (-1016226433101956)],
    ![(-11410429821354), (-351117591413056), (-39967870026223), (-725428970661715)],
    ![(-4200851761266), (-42602659854358), (-48544389208585), (-1138911530151965)]]
  y0 := 185330283392023
  hy := 10482344006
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
  v0 := ![29432884620661, 15652004585570, 25324661482349, 14753183623949]
  sl := ![(-408615549682646), (-234744555167059), (-351609427642316), (-224636786984848)]
  r := ![12997376440, 14086540532, 12816306990, 12949575817]
  C := ![![(-16557356568702), (-168099641397218), (-40372555046182), (-733685383252113)],
    ![(-2137541090641), (-21701525199244), (-55924905832195), (-1016316305021979)],
    ![(-11396026735977), (-351107680402854), (-39922831467125), (-725512613010523)],
    ![(-4195755286437), (-42597678929843), (-48487278433413), (-1138973922534191)]]
  y0 := 185353868666036
  hy := 13102930007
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
  v0 := ![29399002483931, 15632541482215, 25295506422679, 14734558933297]
  sl := ![(-408620053117704), (-234704617433261), (-351609293103847), (-224589910039593)]
  r := ![7357099066, 7994082782, 7255633833, 7339814095]
  C := ![![(-16535974663165), (-168065134455392), (-40329362920787), (-733803358406789)],
    ![(-2134437723614), (-21693584461330), (-55860981782684), (-1016405245888624)],
    ![(-11381776373107), (-351097875161877), (-39878258292035), (-725595391119501)],
    ![(-4190712089883), (-42592747340068), (-48430763851992), (-1139035672037302)]]
  y0 := 185377208260110
  hy := 10236664067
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
  v0 := ![29365565799350, 15613337718848, 25266734993111, 14716183114755]
  sl := ![(-408624481742982), (-234665205146399), (-351609161377230), (-224543655128553)]
  r := ![12331668382, 13367889882, 12159648793, 12286946126]
  C := ![![(-16514879245573), (-168031084510326), (-40286730621271), (-733919784016491)],
    ![(-2131376379970), (-21685746489617), (-55797897026650), (-1016493021470249)],
    ![(-11367716138428), (-351088201403782), (-39834267933625), (-725677086908248)],
    ![(-4185735437614), (-42587878155038), (-48374994142319), (-1139096615918834)]]
  y0 := 185400240754260
  hy := 12795830083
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

theorem cover (y x : ℝ) (h1 : ((185171387511965 : Int) : ℝ) / S ≤ y) (h2 : y ≤ ((185413036584343 : Int) : ℝ) / S)
    (hx : |x - ((75846316244369 : Int) : ℝ) / S| ≤ ((284290 : Int) : ℝ) / S) : Good y x := by
  rcases le_or_gt y (((185193898174317 : Int) : ℝ) / S) with c0 | c0
  · exact Cert.T1a.box 12 b0 b0_ok y x (abs_sub_div_le 185182642843141 11255331176 (le_trans (by exact div_le_div_S (by decide)) h1) c0) hx
  rcases le_or_gt y (((185222036502257 : Int) : ℝ) / S) with c1 | c1
  · exact Cert.T1a.box 12 b1 b1_ok y x (abs_sub_div_le 185207967338287 14069163970 (le_trans (by exact div_le_div_S (by decide)) c0.le) c1) hx
  rcases le_or_gt y (((185244019570959 : Int) : ℝ) / S) with c2 | c2
  · exact Cert.T1a.box 12 b2 b2_ok y x (abs_sub_div_le 185233028036608 10991534351 (le_trans (by exact div_le_div_S (by decide)) c1.le) c2) hx
  rcases le_or_gt y (((185271498406835 : Int) : ℝ) / S) with c3 | c3
  · exact Cert.T1a.box 12 b3 b3_ok y x (abs_sub_div_le 185257758988897 13739417938 (le_trans (by exact div_le_div_S (by decide)) c2.le) c3) hx
  rcases le_or_gt y (((185292966247361 : Int) : ℝ) / S) with c4 | c4
  · exact Cert.T1a.box 12 b4 b4_ok y x (abs_sub_div_le 185282232327098 10733920263 (le_trans (by exact div_le_div_S (by decide)) c3.le) c4) hx
  rcases le_or_gt y (((185319801048017 : Int) : ℝ) / S) with c5 | c5
  · exact Cert.T1a.box 12 b5 b5_ok y x (abs_sub_div_le 185306383647689 13417400328 (le_trans (by exact div_le_div_S (by decide)) c4.le) c5) hx
  rcases le_or_gt y (((185340765736029 : Int) : ℝ) / S) with c6 | c6
  · exact Cert.T1a.box 12 b6 b6_ok y x (abs_sub_div_le 185330283392023 10482344006 (le_trans (by exact div_le_div_S (by decide)) c5.le) c6) hx
  rcases le_or_gt y (((185366971596043 : Int) : ℝ) / S) with c7 | c7
  · exact Cert.T1a.box 12 b7 b7_ok y x (abs_sub_div_le 185353868666036 13102930007 (le_trans (by exact div_le_div_S (by decide)) c6.le) c7) hx
  rcases le_or_gt y (((185387444924177 : Int) : ℝ) / S) with c8 | c8
  · exact Cert.T1a.box 12 b8 b8_ok y x (abs_sub_div_le 185377208260110 10236664067 (le_trans (by exact div_le_div_S (by decide)) c7.le) c8) hx
  exact Cert.T1a.box 12 b9 b9_ok y x (abs_sub_div_le 185400240754260 12795830083 (le_trans (by exact div_le_div_S (by decide)) c8.le) h2) hx

end Run.R_T1a_0870
#print axioms Run.R_T1a_0870.cover
