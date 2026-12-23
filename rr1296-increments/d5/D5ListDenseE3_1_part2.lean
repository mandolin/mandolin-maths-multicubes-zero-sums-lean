import D5ListDenseE3_1_part0
import D5ListDenseE3_0_eval
namespace D5ListDenseE3_1
open D5InitialDegree D5InitialSeed D5Sparse D5ActualSparse D5ListDense
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def row24 : List Int := [6303744,0,21012480,0,17510400,0,0,0,0,-19961856,0,-33269760,0,0,15803136,-4423680,-12288000,-7372800,-20480000,-11089920,0,-18483200,7004160,19456000,17559040,-11329536,-29491200,-50995200,-26615808,-73932800,-23828736,0,0,0,1254400,12386304,34406400,20643840,57344000,31051776,0,51752960,-19611648,-54476800,-49165312,-3870720,0,-6451200,0,0,6128640,-19611648,-54476800,-49165312,-896000,7458816,29491200,44544000,26615808,73932800,29957376,7004160,19456000,17559040,-9674496,0,0,0,7024640,-1254400]
theorem rowCopy24 : row24=D5ListDenseE3_0.row18 := by decide
#print axioms rowCopy24
def row25 : List Int := [-1437696,17694720,39051264,0,36966400,16809984,91054080,1400832,77824000,52002816,1474560,7597824,0,-70236160,-36966400,0,3072000,-1843200,0,2918400,0,243200,1843200,256000,0,1198080,-7372800,-18643200,-7004160,-37939200,-19296000,0,-1280000,-1216000,-249600,0,24084480,-14450688,0,22880256,0,1906688,14450688,2007040,0,0,0,-2508800,0,0,2508800,0,-10035200,-9533440,0,3354624,-20643840,-61587456,-19611648,-106229760,-44642304,0,-3584000,-3404800,-1397760,0,-28098560,-26693632,0,-1956864]
theorem rowCopy25 : row25=D5ListDenseE3_0.row19 := by decide
#print axioms rowCopy25
def row26 : List Int := [2343064320,0,-12691598400,0,17186539500,0,0,0,0,8298352800,0,-22474705500,0,0,7347499875,-376233984,-2759702400,1018967040,7474194000,-1179813600,0,3195328500,-666247680,-4886973000,-2089253250,-2552176512,-6307891200,-17386799040,-2696716800,-19780605000,-7986303945,0,0,0,464230116,-2042413056,-14981241600,5531535360,40574196000,-6404702400,0,17346069000,-3616773120,-26529282000,-11341660500,-2513125440,0,6806381400,0,0,-4450326300,-3957175296,-29026155600,-12409110900,171032148,39051072,6307891200,24193180440,2696716800,19780605000,3535977645,-728953344,-5346923400,-2285888850,-13664824335,0,0,0,-5040212688,-464230116]
theorem verify26 : isZero (add (compile (-2) (-2) (-3) (E.mul u0 p0)) (scale (-1) (asSparse mo row26)))=true := by decide
#print axioms verify26
def row27 : List Int := [-1805587200,-2329067520,-7733589696,0,9890302500,-1522851840,-18473832000,1427673600,30252690000,-10740242304,2183500800,18906159375,0,-12933472500,-9890302500,0,-445798080,-164602368,0,-291483360,0,273265650,164602368,417935700,0,1579888800,1018967040,3179575539,666247680,8082301500,4902725961,0,195036660,127523970,-345600675,0,-13137396480,-4850731008,0,-8589836160,0,8052971400,4850731008,12316309200,0,0,0,-928460232,0,0,928460232,0,5747610960,3758053320,0,-8576539200,-5531535360,-31026646296,-3616773120,-43875351000,-12848704704,0,-1058770440,-692272980,3752235900,0,-31201316640,-20400860880,0,-10184640300]
theorem verify27 : isZero (add (compile (-2) (-2) (-3) (E.mul v0 q1)) (scale (-1) (asSparse mo row27)))=true := by decide
#print axioms verify27
def row28 : List Int := [0,0,0,0,419352876,0,0,0,0,0,0,-708561756,0,0,299306259,0,0,0,-474122160,0,0,-338396940,0,400551480,285887070,0,0,-1165254336,0,-1308468168,-256909401,0,0,0,32148900,0,0,0,1327542048,0,0,947511432,0,-1121544144,-800483796,0,0,-159825960,0,0,135025380,0,-1304653392,-931175028,-22963500,0,0,1005428376,0,1308468168,391934781,0,465947640,332562510,-247946751,0,0,0,180033840,-32148900]
theorem rowCopy28 : row28=D5ListDenseE3_0.row4 := by decide
#print axioms rowCopy28
def row29 : List Int := [0,0,0,0,654234084,0,0,0,1548799056,0,0,449687295,0,-1105430004,-654234084,0,0,0,0,0,0,16074450,0,19026900,0,0,0,-342497565,0,-738948420,-396450855,0,-31711500,-26790750,-17550675,0,0,0,0,0,0,126023688,0,149170896,0,0,0,-64297800,0,0,64297800,0,-248618160,-210039480,0,0,0,-1199558808,0,-2069055576,-869496768,0,-88792200,-75014100,-98283780,0,-696130848,-588110544,0,-137597292]
theorem rowCopy29 : row29=D5ListDenseE3_0.row5 := by decide
#print axioms rowCopy29
def row30 : List Int := [45755072640,0,-1863248235840,0,18968902178760,0,0,0,0,178783709760,0,-3640234979280,0,0,174645197960,-2980478592,-1235631452328,60685855776,25158829293234,-11376362088,0,231635372514,-5822972064,-2414057744826,-22226040746,-1360119691368,-112804900128,4307741022465,-1038585888,-430571584242,-2658987198715,0,0,0,7448428930761,-5812311168,-2409638005512,118345113504,49062907167786,-22185348552,0,451718346906,-11355533856,-4707718695954,-43343597634,-2057365805040,0,41890253752620,0,0,-4019483193180,-60491090304,-25078084427736,-230891960856,7638917577018,-697246113672,112804900128,37582512730155,1038585888,430571584242,-1360495994465,-31019054976,-12859719929784,-118398435064,-26367764956880,0,0,0,-29050761696138,-7448428930761]
theorem verify30 : isZero (add (compile (-3) (3) (1) (E.mul u0 p0)) (scale (-1) (asSparse mo row30)))=true := by decide
#print axioms verify30
def row31 : List Int := [-55883157120,-5540213376,-21282811560,0,215285792121,-531598464,-241534113840,9785349504,4487331344778,-220251302280,101980964736,23381054911760,0,-41314508538,-215285792121,0,-664734883176,-32647279392,0,-63783110664,0,1174081703704,32647279392,12236045812536,0,1224255090240,60685855776,-1726934088607,5822972064,2645693117340,4372627205947,0,7281308951826,698661295514,-6705063758120,0,-2527983119016,-124157424672,0,-242566820424,0,4465026287064,124157424672,46533615190776,0,0,0,-14896857861522,0,0,14896857861522,0,27690778053666,2657005079274,0,-2387452656960,-118345113504,-28778052764907,-11355533856,-5159437042860,23618615722047,0,-14199475698954,-1362478113906,26151449010960,0,-54000528292314,-5181496802946,0,-25499320738920]
theorem verify31 : isZero (add (compile (-3) (3) (1) (E.mul v0 q1)) (scale (-1) (asSparse mo row31)))=true := by decide
#print axioms verify31
def row32 : List Int := [1959552,0,-544320,0,37800,0,0,0,0,-5334336,0,740880,0,0,3630312,1213056,23400,-168480,-3250,2247336,0,-312130,-1651104,-31850,-3058874,-106200,-64800,-219155,-6223392,-120050,-7906395,0,0,0,284089,-3825792,-73800,531360,10250,-7087752,0,984410,5207328,100450,9647218,1074528,0,-149240,0,0,-1462552,-5738688,-110700,-10631628,-180154,1180728,64800,69915,6223392,120050,6443843,1819584,35100,3371004,-2797200,0,0,0,1791946,-284089]
theorem verify32 : isZero (add (compile (-1) (3) (1) (E.mul u0 p0)) (scale (-1) (asSparse mo row32)))=true := by decide
#print axioms verify32
def row33 : List Int := [3079296,-466560,-2543976,0,60025,4572288,-776160,-6858432,-12250,1767816,699840,-5764176,0,1176490,-60025,0,-60840,-438048,0,596232,0,-894348,438048,91260,0,2223936,-168480,-340691,1651104,-280280,60411,0,-21970,215306,401544,0,-605160,-4357152,0,5930568,0,-8895852,4357152,907740,0,0,0,-568178,0,0,568178,0,-218530,2141594,0,7013952,-531360,-3810171,5207328,-883960,2926211,0,-69290,679042,2532816,0,-689210,6754258,0,3994056]
theorem verify33 : isZero (add (compile (-1) (3) (1) (E.mul v0 q1)) (scale (-1) (asSparse mo row33)))=true := by decide
#print axioms verify33
def row34 : List Int := [-86455296,0,-198126720,0,-113510100,0,0,0,0,138688704,0,158914140,0,0,-55619949,-203489280,-267168000,-233164800,-306130000,-130912320,0,-150003700,163215360,214291000,105002590,-169810176,-223027200,-243663200,-109283328,-143481800,32924199,0,0,0,50836900,109707264,144038400,125706240,165044000,70578816,0,80871560,-87994368,-115530800,-56610092,72554880,0,83135800,0,0,-58195060,-202272768,-265570800,-130129692,-188588500,242365056,223027200,326799000,109283328,143481800,-91119259,375183360,492591000,241369590,160124289,0,0,0,54815440,-50836900]
theorem verify34 : isZero (add (compile (2) (-2) (2) (E.mul u0 p0)) (scale (-1) (asSparse mo row34)))=true := by decide
#print axioms verify34
def row35 : List Int := [-56871936,194641920,40285824,0,71740900,136249344,304106880,46835712,204974000,263821056,66908160,111256959,0,-100437260,-71740900,0,279312000,-243763200,0,195518400,0,67209450,243763200,96013500,0,136255680,-233164800,-324904325,-163215360,-364294700,-39390375,0,-334592500,-234214750,-81611475,0,81185280,-70852608,0,56829696,0,19535208,70852608,27907440,0,0,0,-101673800,0,0,101673800,0,-97253200,-68077240,0,73459584,-125706240,-95647896,-87994368,-196402360,-100754464,0,-180389000,-126272300,-87998460,0,-52432160,-36702512,0,-23721324]
theorem verify35 : isZero (add (compile (2) (-2) (2) (E.mul v0 q1)) (scale (-1) (asSparse mo row35)))=true := by decide
#print axioms verify35
def row36 : List Int := [0,0,0,0,23494275366912,0,0,0,0,0,0,-21661388636160,0,0,4992873267200,0,0,0,9001882681344,0,0,1913030246400,0,-4149804072960,-881893376000,0,0,-17466913308672,0,-11009684275200,-5059008348160,0,0,0,732955152384,0,0,0,50153346367488,0,0,10658311372800,0,-23120336977920,-4913405952000,0,0,9950700404736,0,0,-4587202314240,0,-39838119100416,-8466176409600,263112105984,0,0,27417613713408,0,11009684275200,471806033920,0,-7150431633408,-1519570124800,-22727913635840,0,0,0,-8167214555136,-732955152384]
theorem verify36 : isZero (add (compile (-3) (-2) (0) (E.mul u0 p0)) (scale (-1) (asSparse mo row36)))=true := by decide
#print axioms verify36
def row37 : List Int := [0,0,0,0,5504842137600,0,0,0,23882545889280,0,0,24733518135296,0,-5075386368000,-5504842137600,0,0,0,0,0,0,388659281920,0,843091673088,0,0,0,1889417621504,0,6062834319360,4173416697856,0,271786131456,125291479040,-615875477504,0,0,0,0,0,0,12064301383680,0,26170253770752,0,0,0,-1465910304768,0,0,1465910304768,0,8436463386624,3889149788160,0,0,0,-33409837633536,0,-33778648350720,-368810717184,0,-1514237018112,-698052526080,6862612463616,0,-47003153154048,-21668120248320,0,-19117277577216]
theorem verify37 : isZero (add (compile (-3) (-2) (0) (E.mul v0 q1)) (scale (-1) (asSparse mo row37)))=true := by decide
#print axioms verify37
def row38 : List Int := [56871936,0,-73459584,0,23721324,0,0,0,0,-136255680,0,87998460,0,0,81611475,-136249344,-56829696,87994368,36702512,-195518400,0,126272300,163215360,68077240,234214750,-263821056,-70852608,100754464,-243763200,-101673800,39390375,0,0,0,71740900,-194641920,-81185280,125706240,52432160,-279312000,0,180389000,233164800,97253200,334592500,-304106880,0,196402360,0,0,364294700,-66908160,-27907440,-96013500,100437260,-40285824,70852608,95647896,243763200,101673800,324904325,-46835712,-19535208,-67209450,-111256959,0,0,0,-204974000,-71740900]
theorem verify38 : isZero (add (compile (2) (2) (2) (E.mul u0 p0)) (scale (-1) (asSparse mo row38)))=true := by decide
#print axioms verify38
def row39 : List Int := [86455296,-109707264,-242365056,0,50836900,203489280,-72554880,-375183360,-54815440,169810176,202272768,-160124289,0,188588500,-50836900,0,-70578816,-109283328,0,130912320,0,-241369590,109283328,130129692,0,-138688704,87994368,91119259,-163215360,58195060,-32924199,0,56610092,-105002590,55619949,0,-144038400,-223027200,0,267168000,0,-492591000,223027200,265570800,0,0,0,-143481800,0,0,143481800,0,115530800,-214291000,0,198126720,-125706240,-326799000,233164800,-83135800,243663200,0,-80871560,150003700,-158914140,0,-165044000,306130000,0,113510100]
theorem verify39 : isZero (add (compile (2) (2) (2) (E.mul v0 q1)) (scale (-1) (asSparse mo row39)))=true := by decide
#print axioms verify39
variable {K:Type*} [Field K]
theorem rowEval24 (P:Five (K:=K)) : lev (coeff P) mo row24=D5InitialDegree.eval P (-2:Int) (-1:Int) (2:Int) (E.mul u0 p0) := by
  rw [rowCopy24]
  exact D5ListDenseE3_0.rowEval18 P
theorem zeroRow24 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row24=0 := by
  rw [rowCopy24]
  exact D5ListDenseE3_0.zeroRow18 P hbad hC
theorem rowEval25 (P:Five (K:=K)) : lev (coeff P) mo row25=D5InitialDegree.eval P (-2:Int) (-1:Int) (2:Int) (E.mul v0 q1) := by
  rw [rowCopy25]
  exact D5ListDenseE3_0.rowEval19 P
theorem zeroRow25 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row25=0 := by
  rw [rowCopy25]
  exact D5ListDenseE3_0.zeroRow19 P hbad hC
theorem rowEval26 (P:Five (K:=K)) : lev (coeff P) mo row26=D5InitialDegree.eval P (-2:Int) (-2:Int) (-3:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-2) (-3) (E.mul u0 p0) mo row26 verify26
theorem zeroRow26 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row26=0 := by
  rw [row_lev_eq P (-2) (-2) (-3) (E.mul u0 p0) mo row26 verify26]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval27 (P:Five (K:=K)) : lev (coeff P) mo row27=D5InitialDegree.eval P (-2:Int) (-2:Int) (-3:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-2) (-3) (E.mul v0 q1) mo row27 verify27
theorem zeroRow27 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row27=0 := by
  rw [row_lev_eq P (-2) (-2) (-3) (E.mul v0 q1) mo row27 verify27]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval28 (P:Five (K:=K)) : lev (coeff P) mo row28=D5InitialDegree.eval P (-2:Int) (-2:Int) (0:Int) (E.mul u0 p0) := by
  rw [rowCopy28]
  exact D5ListDenseE3_0.rowEval4 P
theorem zeroRow28 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row28=0 := by
  rw [rowCopy28]
  exact D5ListDenseE3_0.zeroRow4 P hbad hC
theorem rowEval29 (P:Five (K:=K)) : lev (coeff P) mo row29=D5InitialDegree.eval P (-2:Int) (-2:Int) (0:Int) (E.mul v0 q1) := by
  rw [rowCopy29]
  exact D5ListDenseE3_0.rowEval5 P
theorem zeroRow29 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row29=0 := by
  rw [rowCopy29]
  exact D5ListDenseE3_0.zeroRow5 P hbad hC
theorem rowEval30 (P:Five (K:=K)) : lev (coeff P) mo row30=D5InitialDegree.eval P (-3:Int) (3:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-3) (3) (1) (E.mul u0 p0) mo row30 verify30
theorem zeroRow30 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row30=0 := by
  rw [row_lev_eq P (-3) (3) (1) (E.mul u0 p0) mo row30 verify30]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval31 (P:Five (K:=K)) : lev (coeff P) mo row31=D5InitialDegree.eval P (-3:Int) (3:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-3) (3) (1) (E.mul v0 q1) mo row31 verify31
theorem zeroRow31 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row31=0 := by
  rw [row_lev_eq P (-3) (3) (1) (E.mul v0 q1) mo row31 verify31]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval32 (P:Five (K:=K)) : lev (coeff P) mo row32=D5InitialDegree.eval P (-1:Int) (3:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (3) (1) (E.mul u0 p0) mo row32 verify32
theorem zeroRow32 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row32=0 := by
  rw [row_lev_eq P (-1) (3) (1) (E.mul u0 p0) mo row32 verify32]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval33 (P:Five (K:=K)) : lev (coeff P) mo row33=D5InitialDegree.eval P (-1:Int) (3:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (3) (1) (E.mul v0 q1) mo row33 verify33
theorem zeroRow33 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row33=0 := by
  rw [row_lev_eq P (-1) (3) (1) (E.mul v0 q1) mo row33 verify33]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval34 (P:Five (K:=K)) : lev (coeff P) mo row34=D5InitialDegree.eval P (2:Int) (-2:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (2) (-2) (2) (E.mul u0 p0) mo row34 verify34
theorem zeroRow34 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row34=0 := by
  rw [row_lev_eq P (2) (-2) (2) (E.mul u0 p0) mo row34 verify34]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval35 (P:Five (K:=K)) : lev (coeff P) mo row35=D5InitialDegree.eval P (2:Int) (-2:Int) (2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (2) (-2) (2) (E.mul v0 q1) mo row35 verify35
theorem zeroRow35 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row35=0 := by
  rw [row_lev_eq P (2) (-2) (2) (E.mul v0 q1) mo row35 verify35]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval36 (P:Five (K:=K)) : lev (coeff P) mo row36=D5InitialDegree.eval P (-3:Int) (-2:Int) (0:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-3) (-2) (0) (E.mul u0 p0) mo row36 verify36
theorem zeroRow36 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row36=0 := by
  rw [row_lev_eq P (-3) (-2) (0) (E.mul u0 p0) mo row36 verify36]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval37 (P:Five (K:=K)) : lev (coeff P) mo row37=D5InitialDegree.eval P (-3:Int) (-2:Int) (0:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-3) (-2) (0) (E.mul v0 q1) mo row37 verify37
theorem zeroRow37 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row37=0 := by
  rw [row_lev_eq P (-3) (-2) (0) (E.mul v0 q1) mo row37 verify37]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval38 (P:Five (K:=K)) : lev (coeff P) mo row38=D5InitialDegree.eval P (2:Int) (2:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (2) (2) (2) (E.mul u0 p0) mo row38 verify38
theorem zeroRow38 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row38=0 := by
  rw [row_lev_eq P (2) (2) (2) (E.mul u0 p0) mo row38 verify38]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval39 (P:Five (K:=K)) : lev (coeff P) mo row39=D5InitialDegree.eval P (2:Int) (2:Int) (2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (2) (2) (2) (E.mul v0 q1) mo row39 verify39
theorem zeroRow39 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row39=0 := by
  rw [row_lev_eq P (2) (2) (2) (E.mul v0 q1) mo row39 verify39]
  exact hbad _ _ _ _ (by simp [bad3])
end D5ListDenseE3_1
