import D5ListDenseE3_0_part0
namespace D5ListDenseE3_0
open D5InitialDegree D5InitialSeed D5Sparse D5ActualSparse D5ListDense
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def row56 : List Int := [-17280,0,-14400,0,-3000,0,0,0,0,-2880,0,-1200,0,0,-120,-44928,-7800,-18720,-3250,-312,0,-130,-3744,-650,-26,-36024,-7200,-6995,-288,-50,-1275,0,0,0,8281,-24192,-4200,-10080,-1750,-168,0,-70,-2016,-350,-14,-43680,0,-18200,0,0,-3640,12096,2100,84,30758,-7656,7200,-11205,288,50,-2365,22464,3900,156,26160,0,0,0,-8918,-8281]
theorem verify56 : isZero (add (compile (-1) (-1) (1) (E.mul u0 p0)) (scale (-1) (asSparse mo row56)))=true := by decide
#print axioms verify56
def row57 : List Int := [-3456,17280,-20616,0,25,-3456,-480,-1728,-250,20136,8640,624,0,10,-25,0,20280,-48672,0,-4056,0,-2028,48672,10140,0,7488,-18720,-28691,3744,520,29211,0,-21970,4394,-4056,0,5880,-14112,0,-1176,0,-588,14112,2940,0,0,0,-16562,0,0,16562,0,-6370,1274,0,-4032,10080,-2331,-2016,-280,2051,0,11830,-2366,4368,0,3430,-686,0,-1176]
theorem verify57 : isZero (add (compile (-1) (-1) (1) (E.mul v0 q1)) (scale (-1) (asSparse mo row57)))=true := by decide
#print axioms verify57
def row58 : List Int := [-262656,0,503424,0,-241224,0,0,0,0,-634752,0,608304,0,0,-383496,-1133568,-1041072,1086336,997694,-1655088,0,1586126,-1369728,-1257962,-1999898,-2742576,-609408,2030509,-968832,-889778,-3620331,0,0,0,2059225,-967680,-888720,927360,851690,-1412880,0,1354010,-1169280,-1073870,-1707230,-5234880,0,5016760,0,0,-6325480,241920,222180,353220,4824470,-2492304,609408,2986251,968832,889778,-2705149,283392,260268,413772,1325136,0,0,0,-3515750,-2059225]
theorem verify58 : isZero (add (compile (-1) (-1) (2) (E.mul u0 p0)) (scale (-1) (asSparse mo row58)))=true := by decide
#print axioms verify58
def row59 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem verify59 : isZero (add (compile (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 0))) (scale (-1) (asSparse mo row59)))=true := by decide
#print axioms verify59
def row60 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
theorem verify60 : isZero (add (compile (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 1))) (scale (-1) (asSparse mo row60)))=true := by decide
#print axioms verify60
def row61 : List Int := [0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
theorem verify61 : isZero (add (compile (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 2))) (scale (-1) (asSparse mo row61)))=true := by decide
#print axioms verify61
def row62 : List Int := [0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem verify62 : isZero (add (compile (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 3))) (scale (-1) (asSparse mo row62)))=true := by decide
#print axioms verify62
def row63 : List Int := [1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
theorem verify63 : isZero (add (compile (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 4))) (scale (-1) (asSparse mo row63)))=true := by decide
#print axioms verify63
variable {K:Type*} [Field K]
theorem zeroRow56 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row56=0 := by
  rw [row_lev_eq P (-1) (-1) (1) (E.mul u0 p0) mo row56 verify56]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow57 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row57=0 := by
  rw [row_lev_eq P (-1) (-1) (1) (E.mul v0 q1) mo row57 verify57]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow58 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row58=0 := by
  rw [row_lev_eq P (-1) (-1) (2) (E.mul u0 p0) mo row58 verify58]
  exact hbad _ _ _ _ (by simp [bad3])
theorem zeroRow59 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row59=0 := by
  rw [row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 0)) mo row59 verify59]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem zeroRow60 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row60=0 := by
  rw [row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 1)) mo row60 verify60]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem zeroRow61 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row61=0 := by
  rw [row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 2)) mo row61 verify61]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem zeroRow62 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row62=0 := by
  rw [row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 3)) mo row62 verify62]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem zeroRow63 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row63=0 := by
  rw [row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 4)) mo row63 verify63]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
end D5ListDenseE3_0
