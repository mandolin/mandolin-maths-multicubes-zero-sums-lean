import D5RayPrimeIdealNorm
namespace D5OddCubicNonsplit
open Polynomial QuadraticAlgebra D5SixNormBridge D5CubicNormMap D5ActualNormGroups D5NormCoeffExact
variable {K:Type*}[Field K]

/-- An actual quadratic nonsquare stays nonsquare in the actual rank3
    cubic algebra, by multiplicative determinant norm. -/
theorem nonsplit_stays (d A:K)(hA:A≠0)(h:¬∃ j:K,j^2= -A):
    ¬∃ j:B d,j^2= -(AdjoinRoot.of (cubicP d) A):=by
  rintro ⟨j,hj⟩
  have H:=congrArg (normMap d) hj
  rw [map_pow,←map_neg,normMap_of] at H
  refine h ⟨normMap d j/(-A),?_⟩
  field_simp
  linear_combination H

/-- Actual normGroup is the usual field-extension determinant norm
    group whenever the quadratic is nonsplit. No alternate quotient. -/
theorem actual_normGroup_eq (A:K):
    normGroup A=MonoidHom.range (Units.map (Algebra.norm K:QuadraticAlgebra K (-A) 0→*K)):=by
  have H:(QuadraticAlgebra.norm:QuadraticAlgebra K (-A) 0→*K)=Algebra.norm K:=by
    ext z
    rw [Algebra.norm_apply]
    change _=(DistribSMul.toLinearMap K (QuadraticAlgebra K (-A) 0) z).det
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
  unfold normGroup
  rw [H]
#print axioms nonsplit_stays
#print axioms actual_normGroup_eq
end D5OddCubicNonsplit
