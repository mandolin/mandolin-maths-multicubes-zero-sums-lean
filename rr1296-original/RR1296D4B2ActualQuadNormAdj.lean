import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Norm.Transitivity
import RR1296D4B2ActualSourceWeights
namespace RR1296D4B2ActualQuadNormAdj
open Module
variable {B : Type*} [CommRing B]
variable (d:B)
theorem actual_quad_relative_norm (z:QuadraticAlgebra B d 0) : Algebra.norm B z=z.re^2-d*z.im^2 := by
  rw [Algebra.norm_apply]
  change (DistribSMul.toLinearMap B (QuadraticAlgebra B d 0) z).det=_
  rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
  simp [QuadraticAlgebra.norm,pow_two,mul_assoc,mul_comm,mul_left_comm]
theorem actual_quad_adj_product (z:QuadraticAlgebra B d 0) (c:B) :
    z*⟨z.re*c,-z.im*c⟩=algebraMap B (QuadraticAlgebra B d 0) ((z.re^2-d*z.im^2)*c) := by
  apply QuadraticAlgebra.ext
  · change z.re*(z.re*c)+d*z.im*(-z.im*c)=(z.re^2-d*z.im^2)*c; ring
  · change z.re*(-z.im*c)+z.im*(z.re*c)+0*z.im*(-z.im*c)=0; ring
variable {K:Type*} [CommRing K] [Algebra K B] [Module.Free K B]

theorem actual_quad_absolute_norm (z:QuadraticAlgebra B d 0) :
    Algebra.norm K z=Algebra.norm K (z.re^2-d*z.im^2) := by
  rw [←actual_quad_relative_norm d]
  exact (Algebra.norm_norm (R:=K) (S:=B) (a:=z)).symm
#print axioms actual_quad_relative_norm
#print axioms actual_quad_adj_product
#print axioms actual_quad_absolute_norm
end RR1296D4B2ActualQuadNormAdj

