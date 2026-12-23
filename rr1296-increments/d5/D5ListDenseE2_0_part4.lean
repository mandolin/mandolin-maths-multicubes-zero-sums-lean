import D5ListDenseE2_0_part0
import D5ListDenseE3_0_eval
namespace D5ListDenseE2_0
open D5InitialDegree D5InitialSeed D5Sparse D5ActualSparse D5ListDense
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def row56 : List Int := [-18468864,13160448,175647552,31809024,-113257816,-5308416,-13057968,88275456,305891518,32175360,-2370816,-87660755,5419008,24513818,-13599264,0,116804688,94228992,282318894,-47114496,94228992,783482986,0,-21042021,48096048,110043648,-39207168,-89307075,15814656,472878120,-95855760,0,-347980633,140361936,-163919184,18468864,274323072,145737216,299929568,-38934192,202203648,1269207302,-7789824,-69667367,50929130,163919184,94228992,1293481046,94228992,1794645138,-69138069,-55021824,-383277895,549967704,-488342569,93145920,172491264,1572783600,108619776,1595519458,18106284,0,1530934834,964047656,-277497220,63871488,1689675488,606327450,566887178,543018536]
theorem verify56 : isZero (add (compile (-2) (2) (1) (E.mul v0 (E.add x0 l0))) (scale (-1) (asSparse mo row56)))=true := by decide
#print axioms verify56
def row57 : List Int := [8847360,0,-11427840,0,3690240,4423680,1845120,-2856960,-1191640,-11346720,0,7328090,-3548160,-1479940,3409175,174292992,72697728,-112564224,-46950616,203411904,70852608,-61740220,-30514176,-12727484,-59875585,313849056,70852608,-133064214,347747328,145045652,4957491,34974720,14587980,189796805,-112015750,169869312,70852608,-109707264,-45758976,200025984,70852608,-59553480,-26966016,-11247544,-57159795,557533056,70852608,-290443464,576073728,240280752,-43606409,263301120,109823080,657379655,-71187875,243302400,0,-157132800,228096000,95139000,-48406050,422737920,176324280,745691980,461584750,194641920,81185280,278285480,687929000,267168000]
theorem verify57 : isZero (add (compile (-2) (2) (2) (E.mul u0 (E.add y0 w0))) (scale (-1) (asSparse mo row57)))=true := by decide
#print axioms verify57
def row58 : List Int := [8847360,-109707264,-142121472,0,18466576,136249344,-13749120,-197277696,-36702512,158396352,158846976,-31118205,0,56610092,-29461201,-203489280,-242305920,-112343040,54815440,64606080,0,-198546810,406978560,296023340,105002590,-398139456,60567552,67416579,-272498688,-29111852,285961344,0,188588500,-234214750,187596625,-194641920,-225223680,-97320960,52432160,53665920,0,-178141040,379146240,273672960,100437260,-546480000,0,32890000,0,0,758367500,10137600,176774400,-207769100,334592500,-150342144,-54853632,-32116224,265402368,29827952,470711901,10598400,-175968400,230849850,-24259875,0,-165044000,204974000,-306130000,-134794000]
theorem rowSum58 : row58=addV D5ListDenseE3_0.row38 D5ListDenseE3_0.row39 := by decide
#print axioms rowSum58
def row59 : List Int := [-61489152,80510976,197939328,18855936,-32558680,-42467328,119017248,207562752,38346814,71318016,44706816,7740733,34062336,7815962,-17644704,0,115533600,243763200,27058350,-60940800,243763200,297853450,0,64154475,48879600,147317760,-96445440,39530445,50872320,134072520,-85433040,0,-138399625,73002000,-88237200,122978304,241934592,214456320,6405344,108294432,403163136,281778566,10644480,98289961,16416554,176474400,243763200,307745750,243763200,578540850,15274875,-147317760,-13172215,146917560,-211401625,20549760,315279360,264641520,174366720,421969570,95694060,0,452427250,250217000,-24616900,140912640,326305760,173176410,202210250,104277800]
theorem verify59 : isZero (add (compile (-2) (2) (2) (E.mul v0 (E.add x0 l0))) (scale (-1) (asSparse mo row59)))=true := by decide
#print axioms verify59
def row60 : List Int := [1327104,0,-3096576,0,1806336,-2654208,-3612672,3096576,4214784,589824,0,-688128,-1769472,-2408448,-196608,-5308416,-7225344,6193152,8429568,2875392,14450688,12673024,1179648,1605632,-573440,4718592,14450688,10522624,5455872,7426048,983040,1179648,1605632,540672,65536,-2654208,-3612672,3096576,4214784,2949120,14450688,12587008,2949120,4014080,-524288,2875392,14450688,12673024,9732096,13246464,1654784,5455872,7426048,2756608,540672,589824,0,-688128,2949120,4014080,1703936,1179648,1605632,1654784,983040,-1769472,-2408448,-524288,-573440,-196608]
theorem verify60 : isZero (add (compile (-1) (-2) (-2) (E.mul u0 (E.add y0 w0))) (scale (-1) (asSparse mo row60)))=true := by decide
#print axioms verify60
def row61 : List Int := [-2654208,-12386304,-15974400,0,6221824,-7077888,-15138816,3538944,11239424,-1376256,6193152,5345280,0,-3670016,-2228224,-1769472,-2752512,1769472,2809856,-983040,0,1015808,-884736,-1433600,-524288,-4472832,-12386304,-8003584,-3538944,-3899392,36864,0,57344,32768,-69632,-7077888,-15138816,3538944,11239424,-6291456,0,5242880,0,-3670016,-2097152,-983040,0,1015808,0,0,-524288,-3538944,-3899392,-1048576,32768,-1376256,6193152,5345280,0,-3670016,-4456448,-884736,-1433600,-524288,36864,0,-3670016,-2097152,-524288,-2228224]
theorem rowSum61 : row61=addV D5ListDenseE3_0.row40 D5ListDenseE3_0.row41 := by decide
#print axioms rowSum61
def row62 : List Int := [1327104,5308416,9437184,8257536,3211264,2654208,11280384,16072704,9289728,2949120,8257536,8847360,1769472,5029888,1376256,0,147456,294912,229376,73728,294912,446464,0,229376,49152,-442368,-884736,-684032,-442368,-991232,-491520,0,-24576,-12288,36864,2654208,11280384,16072704,9289728,7667712,23887872,22024192,6488064,13549568,2621440,73728,294912,446464,294912,663552,180224,-442368,-991232,-389120,-12288,2949120,8257536,8847360,6488064,13549568,4849664,0,229376,180224,-491520,1769472,5029888,2621440,49152,1376256]
theorem verify62 : isZero (add (compile (-1) (-2) (-2) (E.mul v0 (E.add x0 l0))) (scale (-1) (asSparse mo row62)))=true := by decide
#print axioms verify62
def row63 : List Int := [331776,0,-774144,0,451584,-331776,-451584,387072,526848,101376,0,-118272,-55296,-75264,7680,-663552,-903168,774144,1053696,82944,903168,904960,-92160,-125440,-41216,423936,903168,507136,202752,275968,20736,-92160,-125440,-34560,6400,-331776,-451584,387072,526848,313344,903168,636160,-36864,-50176,-2816,82944,903168,904960,497664,677376,-27904,202752,275968,170752,-34560,101376,0,-118272,-36864,-50176,15872,-92160,-125440,-27904,20736,-55296,-75264,-2816,-41216,7680]
theorem verify63 : isZero (add (compile (-1) (-2) (-1) (E.mul u0 (E.add y0 w0))) (scale (-1) (asSparse mo row63)))=true := by decide
#print axioms verify63
def row64 : List Int := [-663552,-774144,162816,0,-288512,-110592,-172032,110592,175616,107520,774144,700416,0,-3584,-18688,552960,215040,-1105920,-878080,-61440,0,58880,552960,663040,2560,-1053696,-1548288,-810496,-110592,-168448,36864,0,-448000,-64000,-300800,-110592,-172032,110592,175616,-6144,0,6656,0,-3584,-512,-61440,0,58880,0,0,2560,-110592,-168448,-5632,-64000,107520,774144,700416,0,-3584,-37376,552960,663040,2560,36864,0,-3584,-512,2560,-18688]
theorem rowSum64 : row64=addV D5ListDenseE3_0.row42 D5ListDenseE3_0.row43 := by decide
#print axioms rowSum64
def row65 : List Int := [331776,663552,460800,129024,12544,331776,801792,534528,91392,119808,129024,36096,55296,78592,10752,0,460800,460800,89600,230400,460800,371200,0,89600,38400,552960,552960,267520,276480,551680,99840,0,384000,192000,230400,331776,801792,534528,91392,350208,940032,643840,73728,104192,3328,230400,460800,371200,460800,652800,51200,276480,551680,175360,192000,119808,129024,36096,73728,104192,22016,0,89600,51200,99840,55296,78592,3328,38400,10752]
theorem verify65 : isZero (add (compile (-1) (-2) (-1) (E.mul v0 (E.add x0 l0))) (scale (-1) (asSparse mo row65)))=true := by decide
#print axioms verify65
def row66 : List Int := [0,0,0,0,331776,0,0,0,331776,0,0,0,0,0,0,0,0,0,663552,0,0,663552,0,0,0,0,0,331776,0,331776,0,0,0,0,0,0,0,0,331776,0,0,331776,0,0,0,0,0,663552,0,663552,0,0,331776,331776,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem verify66 : isZero (add (compile (-1) (-2) (0) (E.mul u0 (E.add y0 w0))) (scale (-1) (asSparse mo row66)))=true := by decide
#print axioms verify66
def row67 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem rowCopy67 : row67=D5ListDenseE3_0.row59 := by decide
#print axioms rowCopy67
def row68 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
theorem rowCopy68 : row68=D5ListDenseE3_0.row60 := by decide
#print axioms rowCopy68
def row69 : List Int := [0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
theorem rowCopy69 : row69=D5ListDenseE3_0.row61 := by decide
#print axioms rowCopy69
def row70 : List Int := [0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem rowCopy70 : row70=D5ListDenseE3_0.row62 := by decide
#print axioms rowCopy70
def row71 : List Int := [1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
theorem rowCopy71 : row71=D5ListDenseE3_0.row63 := by decide
#print axioms rowCopy71
variable {K:Type*} [Field K]
theorem zeroRow56 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row56=0 := by
  rw [row_lev_eq P (-2) (2) (1) (E.mul v0 (E.add x0 l0)) mo row56 verify56]
  exact hbad _ _ _ _ (by simp [bad2])
theorem zeroRow57 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row57=0 := by
  rw [row_lev_eq P (-2) (2) (2) (E.mul u0 (E.add y0 w0)) mo row57 verify57]
  exact hbad _ _ _ _ (by simp [bad2])
theorem zeroRow58 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row58=0 := by
  rw [rowSum58,lev_add _ _ _ _ (by decide) (by decide)]
  change lev (coeff P) D5ListDenseE3_0.mo D5ListDenseE3_0.row38+lev (coeff P) D5ListDenseE3_0.mo D5ListDenseE3_0.row39=0
  rw [D5ListDenseE3_0.rowEval38 P,D5ListDenseE3_0.rowEval39 P]
  exact hbad (-2:Int) (2:Int) (2:Int) (E.add (E.mul u0 p0) (E.mul v0 q1)) (by simp [bad2])
theorem zeroRow59 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row59=0 := by
  rw [row_lev_eq P (-2) (2) (2) (E.mul v0 (E.add x0 l0)) mo row59 verify59]
  exact hbad _ _ _ _ (by simp [bad2])
theorem zeroRow60 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row60=0 := by
  rw [row_lev_eq P (-1) (-2) (-2) (E.mul u0 (E.add y0 w0)) mo row60 verify60]
  exact hbad _ _ _ _ (by simp [bad2])
theorem zeroRow61 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row61=0 := by
  rw [rowSum61,lev_add _ _ _ _ (by decide) (by decide)]
  change lev (coeff P) D5ListDenseE3_0.mo D5ListDenseE3_0.row40+lev (coeff P) D5ListDenseE3_0.mo D5ListDenseE3_0.row41=0
  rw [D5ListDenseE3_0.rowEval40 P,D5ListDenseE3_0.rowEval41 P]
  exact hbad (-1:Int) (-2:Int) (-2:Int) (E.add (E.mul u0 p0) (E.mul v0 q1)) (by simp [bad2])
theorem zeroRow62 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row62=0 := by
  rw [row_lev_eq P (-1) (-2) (-2) (E.mul v0 (E.add x0 l0)) mo row62 verify62]
  exact hbad _ _ _ _ (by simp [bad2])
theorem zeroRow63 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row63=0 := by
  rw [row_lev_eq P (-1) (-2) (-1) (E.mul u0 (E.add y0 w0)) mo row63 verify63]
  exact hbad _ _ _ _ (by simp [bad2])
theorem zeroRow64 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row64=0 := by
  rw [rowSum64,lev_add _ _ _ _ (by decide) (by decide)]
  change lev (coeff P) D5ListDenseE3_0.mo D5ListDenseE3_0.row42+lev (coeff P) D5ListDenseE3_0.mo D5ListDenseE3_0.row43=0
  rw [D5ListDenseE3_0.rowEval42 P,D5ListDenseE3_0.rowEval43 P]
  exact hbad (-1:Int) (-2:Int) (-1:Int) (E.add (E.mul u0 p0) (E.mul v0 q1)) (by simp [bad2])
theorem zeroRow65 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row65=0 := by
  rw [row_lev_eq P (-1) (-2) (-1) (E.mul v0 (E.add x0 l0)) mo row65 verify65]
  exact hbad _ _ _ _ (by simp [bad2])
theorem zeroRow66 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row66=0 := by
  rw [row_lev_eq P (-1) (-2) (0) (E.mul u0 (E.add y0 w0)) mo row66 verify66]
  exact hbad _ _ _ _ (by simp [bad2])
theorem rowEval67 (P:Five (K:=K)) : lev (coeff P) mo row67=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 0)) := by
  rw [rowCopy67]
  exact D5ListDenseE3_0.rowEval59 P
theorem zeroRow67 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row67=0 := by
  rw [rowEval67 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval68 (P:Five (K:=K)) : lev (coeff P) mo row68=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 1)) := by
  rw [rowCopy68]
  exact D5ListDenseE3_0.rowEval60 P
theorem zeroRow68 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row68=0 := by
  rw [rowEval68 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval69 (P:Five (K:=K)) : lev (coeff P) mo row69=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 2)) := by
  rw [rowCopy69]
  exact D5ListDenseE3_0.rowEval61 P
theorem zeroRow69 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row69=0 := by
  rw [rowEval69 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval70 (P:Five (K:=K)) : lev (coeff P) mo row70=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 3)) := by
  rw [rowCopy70]
  exact D5ListDenseE3_0.rowEval62 P
theorem zeroRow70 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row70=0 := by
  rw [rowEval70 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval71 (P:Five (K:=K)) : lev (coeff P) mo row71=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 4)) := by
  rw [rowCopy71]
  exact D5ListDenseE3_0.rowEval63 P
theorem zeroRow71 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row71=0 := by
  rw [rowEval71 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
end D5ListDenseE2_0
