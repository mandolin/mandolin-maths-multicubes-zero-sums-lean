import D5ListDenseE3_1_part0
import D5ListDenseE3_0_eval
namespace D5ListDenseE3_1
open D5InitialDegree D5InitialSeed D5Sparse D5ActualSparse D5ListDense
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def row56 : List Int := [520473600,0,2060208000,0,2038747500,0,0,0,0,1940932800,0,3841429500,0,0,1809515475,23003136,90105600,45527040,178334000,79974336,0,158282540,42891264,168009400,149118814,56448768,-665395200,-1023388640,-590579712,-2313360200,-763004505,0,0,0,9572836,421134336,1649625600,833495040,3264884000,1464145536,0,2897788040,785240064,3075864400,2730021364,149106048,0,295105720,0,0,278020652,-987033600,-3866310000,-3431591100,1045772,92657280,665395200,1318494360,590579712,2313360200,1041025157,-53913600,-211185000,-187439850,-3208514175,0,0,0,-350513072,-9572836]
theorem verify56 : isZero (add (compile (2) (2) (-2) (E.mul u0 p0)) (scale (-1) (asSparse mo row56)))=true := by decide
#print axioms verify56
def row57 : List Int := [-37407744,336199680,1083921024,0,1156680100,-316735488,-71829120,-1217452032,-2455522000,-1155750144,1292267520,276584319,0,2179428820,-1156680100,0,6165120,-3115008,0,-5808192,0,-22325238,3115008,23697180,0,-10131264,45527040,158253979,-42891264,-9726860,-167980839,0,834860,-786526,-685971,0,2066373120,-1044062208,0,-1946740992,0,-7482785688,1044062208,7942621680,0,0,0,-19145672,0,0,19145672,0,279821360,-263621176,0,185480064,-833495040,-6106330776,785240064,178076360,6284407136,0,-15284360,14399476,25117092,0,-5122883360,4826295376,0,-229917996]
theorem verify57 : isZero (add (compile (2) (2) (-2) (E.mul v0 q1)) (scale (-1) (asSparse mo row57)))=true := by decide
#print axioms verify57
def row58 : List Int := [61559419392,0,-2506836356352,0,25520986794528,0,0,0,0,-1348607280384,0,27459142681152,0,0,7386122280992,531598464,220387351176,-10823935392,-4487331344778,63783110664,0,-1298695003242,-5822972064,-2414057744826,-698661295514,242430771528,-112804900128,-28321967013723,-32647279392,-13534740815778,-4615574540395,0,0,0,236951847729,-5812311168,-2409638005512,118345113504,49062907167786,-697382162568,0,14199475698954,63666334368,26394460745562,7638917577018,220381471872,0,-4487211635616,0,0,-2413993344672,-135512958528,-56180263869252,-16259335975428,-43343597634,-22049299656,112804900128,23834755378107,32647279392,13534740815778,2201581195723,12394119744,5138290280196,1487091413444,-28324352298560,0,0,0,5181496802946,-236951847729]
theorem verify58 : isZero (add (compile (3) (3) (1) (E.mul u0 p0)) (scale (-1) (asSparse mo row58)))=true := by decide
#print axioms verify58
def row59 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem rowCopy59 : row59=D5ListDenseE3_0.row59 := by decide
#print axioms rowCopy59
def row60 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
theorem rowCopy60 : row60=D5ListDenseE3_0.row60 := by decide
#print axioms rowCopy60
def row61 : List Int := [0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
theorem rowCopy61 : row61=D5ListDenseE3_0.row61 := by decide
#print axioms rowCopy61
def row62 : List Int := [0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem rowCopy62 : row62=D5ListDenseE3_0.row62 := by decide
#print axioms rowCopy62
def row63 : List Int := [1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
theorem rowCopy63 : row63=D5ListDenseE3_0.row63 := by decide
#print axioms rowCopy63
variable {K:Type*} [Field K]
theorem rowEval56 (P:Five (K:=K)) : lev (coeff P) mo row56=D5InitialDegree.eval P (2:Int) (2:Int) (-2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (2) (2) (-2) (E.mul u0 p0) mo row56 verify56
theorem zeroRow56 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row56=0 := by
  rw [row_lev_eq P (2) (2) (-2) (E.mul u0 p0) mo row56 verify56]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval57 (P:Five (K:=K)) : lev (coeff P) mo row57=D5InitialDegree.eval P (2:Int) (2:Int) (-2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (2) (2) (-2) (E.mul v0 q1) mo row57 verify57
theorem zeroRow57 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row57=0 := by
  rw [row_lev_eq P (2) (2) (-2) (E.mul v0 q1) mo row57 verify57]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval58 (P:Five (K:=K)) : lev (coeff P) mo row58=D5InitialDegree.eval P (3:Int) (3:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (3) (3) (1) (E.mul u0 p0) mo row58 verify58
theorem zeroRow58 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row58=0 := by
  rw [row_lev_eq P (3) (3) (1) (E.mul u0 p0) mo row58 verify58]
  exact hbad _ _ _ _ (by simp [bad3])
theorem rowEval59 (P:Five (K:=K)) : lev (coeff P) mo row59=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 0)) := by
  rw [rowCopy59]
  exact D5ListDenseE3_0.rowEval59 P
theorem zeroRow59 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row59=0 := by
  rw [rowEval59 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval60 (P:Five (K:=K)) : lev (coeff P) mo row60=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 1)) := by
  rw [rowCopy60]
  exact D5ListDenseE3_0.rowEval60 P
theorem zeroRow60 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row60=0 := by
  rw [rowEval60 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval61 (P:Five (K:=K)) : lev (coeff P) mo row61=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 2)) := by
  rw [rowCopy61]
  exact D5ListDenseE3_0.rowEval61 P
theorem zeroRow61 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row61=0 := by
  rw [rowEval61 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval62 (P:Five (K:=K)) : lev (coeff P) mo row62=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 3)) := by
  rw [rowCopy62]
  exact D5ListDenseE3_0.rowEval62 P
theorem zeroRow62 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row62=0 := by
  rw [rowEval62 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval63 (P:Five (K:=K)) : lev (coeff P) mo row63=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 4)) := by
  rw [rowCopy63]
  exact D5ListDenseE3_0.rowEval63 P
theorem zeroRow63 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row63=0 := by
  rw [rowEval63 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
end D5ListDenseE3_1
