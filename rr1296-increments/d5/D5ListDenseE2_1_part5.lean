import D5ListDenseE2_1_part0
import D5ListDenseE3_1
import D5ListDenseE2_0
import D5ListDenseE3_0_eval
namespace D5ListDenseE2_1
open D5InitialDegree D5InitialSeed D5Sparse D5ActualSparse D5ListDense
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
def row72 : List Int := [0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem rowCopy72 : row72=D5ListDenseE3_0.row62 := by decide
#print axioms rowCopy72
def row73 : List Int := [1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
theorem rowCopy73 : row73=D5ListDenseE3_0.row63 := by decide
#print axioms rowCopy73
variable {K:Type*} [Field K]
theorem rowEval72 (P:Five (K:=K)) : lev (coeff P) mo row72=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 3)) := by
  rw [rowCopy72]
  exact D5ListDenseE3_0.rowEval62 P
theorem zeroRow72 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row72=0 := by
  rw [rowEval72 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
theorem rowEval73 (P:Five (K:=K)) : lev (coeff P) mo row73=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 4)) := by
  rw [rowCopy73]
  exact D5ListDenseE3_0.rowEval63 P
theorem zeroRow73 (P:Five (K:=K)) (hbad:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0) (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) : lev (coeff P) mo row73=0 := by
  rw [rowEval73 P]
  simp only [D5InitialDegree.eval,coeff]
  simp [hC]
end D5ListDenseE2_1
