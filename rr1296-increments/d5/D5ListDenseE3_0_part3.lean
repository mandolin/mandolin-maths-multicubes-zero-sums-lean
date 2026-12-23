import D5ListDenseE3_0_part0
namespace D5ListDenseE3_0
open D5InitialDegree D5InitialSeed D5Sparse D5ActualSparse D5ListDense
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def row40 : List Int := [2211840,0,-5160960,0,3010560,0,0,0,0,2949120,0,-3440640,0,0,983040,-1769472,-2408448,2064384,2809856,-786432,0,917504,-1179648,-1605632,-524288,-6094848,-14450688,-8916992,-4718592,-6422528,-1572864,0,0,0,65536,-7077888,-9633792,8257536,11239424,-3145728,0,3670016,-4718592,-6422528,-2097152,-983040,0,1146880,0,0,-655360,-3538944,-4816896,-1572864,32768,5111808,14450688,10063872,4718592,6422528,917504,-884736,-1204224,-393216,-1044480,0,0,0,-524288,-65536]
theorem verify40 : isZero (add (compile (-1) (-2) (-2) (E.mul u0 p0)) (scale (-1) (asSparse mo row40)))=true := by decide
#print axioms verify40
def row41 : List Int := [-4866048,-12386304,-10813440,0,3211264,-7077888,-15138816,3538944,11239424,-4325376,6193152,8785920,0,-3670016,-3211264,0,-344064,-294912,0,-196608,0,98304,294912,172032,0,1622016,2064384,913408,1179648,2523136,1609728,0,57344,32768,-135168,0,-5505024,-4718592,0,-3145728,0,1572864,4718592,2752512,0,0,0,-131072,0,0,131072,0,917504,524288,0,-6488064,-8257536,-4718592,-4718592,-10092544,-5373952,0,-229376,-131072,1081344,0,-3670016,-2097152,0,-2162688]
theorem verify41 : isZero (add (compile (-1) (-2) (-2) (E.mul v0 q1)) (scale (-1) (asSparse mo row41)))=true := by decide
#print axioms verify41
def row42 : List Int := [-221184,0,516096,0,-301056,0,0,0,0,-73728,0,86016,0,0,-6144,552960,752640,-645120,-878080,15360,0,-17920,92160,125440,2560,-316416,-903168,-632576,-18432,-25088,2304,0,0,0,6400,-110592,-150528,129024,175616,-3072,0,3584,-18432,-25088,-512,-61440,0,71680,0,0,-10240,-110592,-150528,-3072,-64000,254976,903168,704256,18432,25088,-12544,552960,752640,15360,159744,0,0,0,2560,-6400]
theorem verify42 : isZero (add (compile (-1) (-2) (-1) (E.mul u0 p0)) (scale (-1) (asSparse mo row42)))=true := by decide
#print axioms verify42
def row43 : List Int := [-442368,-774144,-353280,0,12544,-110592,-172032,110592,175616,181248,774144,614400,0,-3584,-12544,0,-537600,-460800,0,-76800,0,76800,460800,537600,0,-737280,-645120,-177920,-92160,-143360,34560,0,-448000,-64000,-307200,0,-21504,-18432,0,-3072,0,3072,18432,21504,0,0,0,-12800,0,0,12800,0,-17920,-2560,0,-147456,-129024,-3840,-18432,-28672,-24832,0,-89600,-12800,-122880,0,-3584,-512,0,-12288]
theorem verify43 : isZero (add (compile (-1) (-2) (-1) (E.mul v0 q1)) (scale (-1) (asSparse mo row43)))=true := by decide
#print axioms verify43
def row44 : List Int := [0,0,0,0,-331776,0,0,0,0,0,0,0,0,0,0,0,0,0,-663552,0,0,0,0,0,0,0,0,-331776,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,331776,0,0,0,0,663552,0,331776,0,0,0,0,0]
theorem verify44 : isZero (add (compile (-1) (-2) (0) (E.mul u0 p0)) (scale (-1) (asSparse mo row44)))=true := by decide
#print axioms verify44
def row45 : List Int := [0,0,0,0,0,0,0,0,0,0,0,331776,0,0,0,0,0,0,0,0,0,0,0,663552,0,0,0,-331776,0,0,331776,0,-663552,0,-331776,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem verify45 : isZero (add (compile (-1) (-2) (0) (E.mul v0 q1)) (scale (-1) (asSparse mo row45)))=true := by decide
#print axioms verify45
def row46 : List Int := [-442368,0,-737280,0,-307200,0,0,0,0,-147456,0,-122880,0,0,-12288,-774144,-537600,-645120,-448000,-21504,0,-17920,-129024,-89600,-3584,-353280,-460800,-177920,-18432,-12800,-3840,0,0,0,12544,-110592,-76800,-92160,-64000,-3072,0,-2560,-18432,-12800,-512,-172032,0,-143360,0,0,-28672,110592,76800,3072,175616,181248,460800,34560,18432,12800,-24832,774144,537600,21504,614400,0,0,0,-3584,-12544]
theorem verify46 : isZero (add (compile (-1) (-2) (1) (E.mul u0 p0)) (scale (-1) (asSparse mo row46)))=true := by decide
#print axioms verify46
def row47 : List Int := [-221184,552960,-316416,0,6400,-110592,-61440,-110592,-64000,254976,552960,159744,0,2560,-6400,0,752640,-903168,0,-150528,0,-150528,903168,752640,0,516096,-645120,-632576,129024,71680,704256,0,-878080,175616,-301056,0,15360,-18432,0,-3072,0,-3072,18432,15360,0,0,0,-25088,0,0,25088,0,-17920,3584,0,-73728,92160,2304,-18432,-10240,-12544,0,125440,-25088,86016,0,2560,-512,0,-6144]
theorem verify47 : isZero (add (compile (-1) (-2) (1) (E.mul v0 q1)) (scale (-1) (asSparse mo row47)))=true := by decide
#print axioms verify47
def row48 : List Int := [-4866048,0,1622016,0,-135168,0,0,0,0,-6488064,0,1081344,0,0,-2162688,-12386304,-344064,2064384,57344,-5505024,0,917504,-8257536,-229376,-3670016,-10813440,-294912,913408,-4718592,-131072,-4718592,0,0,0,3211264,-7077888,-196608,1179648,32768,-3145728,0,524288,-4718592,-131072,-2097152,-15138816,0,2523136,0,0,-10092544,3538944,98304,1572864,11239424,-4325376,294912,1609728,4718592,131072,-5373952,6193152,172032,2752512,8785920,0,0,0,-3670016,-3211264]
theorem verify48 : isZero (add (compile (-1) (-2) (2) (E.mul u0 p0)) (scale (-1) (asSparse mo row48)))=true := by decide
#print axioms verify48
def row49 : List Int := [2211840,-1769472,-6094848,0,65536,-7077888,-983040,-3538944,32768,5111808,-884736,-1044480,0,-524288,-65536,0,-2408448,-14450688,0,-9633792,0,-4816896,14450688,-1204224,0,-5160960,2064384,-8916992,8257536,1146880,10063872,0,2809856,11239424,3010560,0,-786432,-4718592,0,-3145728,0,-1572864,4718592,-393216,0,0,0,-6422528,0,0,6422528,0,917504,3670016,0,2949120,-1179648,-1572864,-4718592,-655360,917504,0,-1605632,-6422528,-3440640,0,-524288,-2097152,0,983040]
theorem verify49 : isZero (add (compile (-1) (-2) (2) (E.mul v0 q1)) (scale (-1) (asSparse mo row49)))=true := by decide
#print axioms verify49
def row50 : List Int := [179712,0,-614016,0,524472,0,0,0,0,524160,0,-895440,0,0,382200,-635904,-1855824,1086336,3170366,-1352400,0,2310350,-927360,-2706410,-1972250,-1260240,-1936512,-1239635,-1411200,-4118450,-2854635,0,0,0,444889,-801792,-2339952,1369728,3997418,-1705200,0,2913050,-1169280,-3412430,-2486750,-1664832,0,2844088,0,0,-2427880,-200448,-584988,-426300,705686,-404592,1936512,4083723,1411200,4118450,426755,-158976,-463956,-338100,-427440,0,0,0,-1121894,-444889]
theorem verify50 : isZero (add (compile (-1) (-1) (-2) (E.mul u0 p0)) (scale (-1) (asSparse mo row50)))=true := by decide
#print axioms verify50
def row51 : List Int := [-262656,-1133568,-2742576,0,2059225,-967680,-5234880,241920,4824470,-2492304,283392,1325136,0,-3515750,-2059225,0,-1041072,-609408,0,-888720,0,222180,609408,260268,0,503424,1086336,2030509,927360,5016760,2986251,0,997694,851690,-241224,0,-1655088,-968832,0,-1412880,0,353220,968832,413772,0,0,0,-889778,0,0,889778,0,1586126,1354010,0,-634752,-1369728,-3620331,-1169280,-6325480,-2705149,0,-1257962,-1073870,608304,0,-1999898,-1707230,0,-383496]
theorem verify51 : isZero (add (compile (-1) (-1) (-2) (E.mul v0 q1)) (scale (-1) (asSparse mo row51)))=true := by decide
#print axioms verify51
def row52 : List Int := [-3456,0,7488,0,-4056,0,0,0,0,-4032,0,4368,0,0,-1176,17280,20280,-18720,-21970,5880,0,-6370,10080,11830,3430,-20616,-48672,-28691,-14112,-16562,-2331,0,0,0,25,-3456,-4056,3744,4394,-1176,0,1274,-2016,-2366,-686,-480,0,520,0,0,-280,-1728,-2028,-588,-250,20136,48672,29211,14112,16562,2051,8640,10140,2940,624,0,0,0,10,-25]
theorem verify52 : isZero (add (compile (-1) (-1) (-1) (E.mul u0 p0)) (scale (-1) (asSparse mo row52)))=true := by decide
#print axioms verify52
def row53 : List Int := [-17280,-44928,-36024,0,8281,-24192,-43680,12096,30758,-7656,22464,26160,0,-8918,-8281,0,-7800,-7200,0,-4200,0,2100,7200,3900,0,-14400,-18720,-6995,-10080,-18200,-11205,0,-3250,-1750,-3000,0,-312,-288,0,-168,0,84,288,156,0,0,0,-50,0,0,50,0,-130,-70,0,-2880,-3744,-1275,-2016,-3640,-2365,0,-650,-350,-1200,0,-26,-14,0,-120]
theorem verify53 : isZero (add (compile (-1) (-1) (-1) (E.mul v0 q1)) (scale (-1) (asSparse mo row53)))=true := by decide
#print axioms verify53
def row54 : List Int := [0,0,0,0,-5832,0,0,0,0,0,0,3888,0,0,-648,0,0,0,-13122,0,0,-1458,0,4374,486,0,0,-8019,0,-1458,405,0,0,0,729,0,0,0,-4374,0,0,-486,0,1458,162,0,0,-5832,0,0,1944,0,2916,324,4374,0,0,2187,0,1458,1539,0,8748,972,6480,0,0,0,-486,-729]
theorem verify54 : isZero (add (compile (-1) (-1) (0) (E.mul u0 p0)) (scale (-1) (asSparse mo row54)))=true := by decide
#print axioms verify54
def row55 : List Int := [0,0,0,0,729,0,0,0,4374,0,0,6480,0,-486,-729,0,0,0,0,0,0,2916,0,8748,0,0,0,-8019,0,-5832,2187,0,-13122,-4374,-5832,0,0,0,0,0,0,324,0,972,0,0,0,-1458,0,0,1458,0,-1458,-486,0,0,0,405,0,1944,1539,0,4374,1458,3888,0,486,162,0,-648]
theorem verify55 : isZero (add (compile (-1) (-1) (0) (E.mul v0 q1)) (scale (-1) (asSparse mo row55)))=true := by decide
#print axioms verify55
variable {K:Type*} [Field K]
theorem zeroRow40 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row40=0 := by
  rw [row_lev_eq P (-1) (-2) (-2) (E.mul u0 p0) mo row40 verify40]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow41 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row41=0 := by
  rw [row_lev_eq P (-1) (-2) (-2) (E.mul v0 q1) mo row41 verify41]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow42 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row42=0 := by
  rw [row_lev_eq P (-1) (-2) (-1) (E.mul u0 p0) mo row42 verify42]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow43 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row43=0 := by
  rw [row_lev_eq P (-1) (-2) (-1) (E.mul v0 q1) mo row43 verify43]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow44 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row44=0 := by
  rw [row_lev_eq P (-1) (-2) (0) (E.mul u0 p0) mo row44 verify44]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow45 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row45=0 := by
  rw [row_lev_eq P (-1) (-2) (0) (E.mul v0 q1) mo row45 verify45]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow46 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row46=0 := by
  rw [row_lev_eq P (-1) (-2) (1) (E.mul u0 p0) mo row46 verify46]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow47 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row47=0 := by
  rw [row_lev_eq P (-1) (-2) (1) (E.mul v0 q1) mo row47 verify47]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow48 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row48=0 := by
  rw [row_lev_eq P (-1) (-2) (2) (E.mul u0 p0) mo row48 verify48]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow49 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row49=0 := by
  rw [row_lev_eq P (-1) (-2) (2) (E.mul v0 q1) mo row49 verify49]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow50 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row50=0 := by
  rw [row_lev_eq P (-1) (-1) (-2) (E.mul u0 p0) mo row50 verify50]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow51 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row51=0 := by
  rw [row_lev_eq P (-1) (-1) (-2) (E.mul v0 q1) mo row51 verify51]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow52 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row52=0 := by
  rw [row_lev_eq P (-1) (-1) (-1) (E.mul u0 p0) mo row52 verify52]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow53 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row53=0 := by
  rw [row_lev_eq P (-1) (-1) (-1) (E.mul v0 q1) mo row53 verify53]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow54 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row54=0 := by
  rw [row_lev_eq P (-1) (-1) (0) (E.mul u0 p0) mo row54 verify54]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow55 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row55=0 := by
  rw [row_lev_eq P (-1) (-1) (0) (E.mul v0 q1) mo row55 verify55]
  exact hbad _ _ _ _ (by simp [bad3])
end D5ListDenseE3_0
