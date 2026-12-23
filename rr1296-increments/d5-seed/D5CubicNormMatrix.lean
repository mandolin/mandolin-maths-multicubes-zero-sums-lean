import D5NormLocalActual
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
namespace D5CubicNormMatrix
open Matrix D5ActualLocalRay
variable {K:Type*}[Field K]

/-- Multiplication by a+bθ+cθ² in the basis 1,θ,θ², θ³=d. -/
def M (d a b c:K):Matrix (Fin 3) (Fin 3) K :=
  fun i j => (![![a,d*c,d*b],![b,a,d*c],![c,b,a]] i) j

theorem actual_det_norm (d a b c:K):(M d a b c).det=cubicNorm d a b c:=by
  rw [Matrix.det_fin_three]
  simp [M,cubicNorm]
  ring

theorem actual_M_mul (d a b c x y z:K):
    M d a b c * M d x y z =
      M d (a*x+d*(b*z+c*y)) (a*y+b*x+d*c*z) (a*z+b*y+c*x):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem actual_norm_mul (d a b c x y z:K):
    cubicNorm d a b c*cubicNorm d x y z=
      cubicNorm d (a*x+d*(b*z+c*y)) (a*y+b*x+d*c*z) (a*z+b*y+c*x):=by
  rw [←actual_det_norm,←actual_det_norm,←Matrix.det_mul,actual_M_mul,actual_det_norm]

theorem actual_norm_scalar (d s:K):
    cubicNorm d s 0 0=s^3:=by simp [cubicNorm]

#print axioms actual_det_norm
#print axioms actual_M_mul
#print axioms actual_norm_mul
#print axioms actual_norm_scalar
end D5CubicNormMatrix
