import D5PhaseBeforeHasse
namespace D5NormTowerMap
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5NormCoeffExact
open D5CubicNormMap D5GeneralCubicRepr D5NormDivisibility D5QuadraticCubicNorm
variable {K:Type*}[Field K]

/-- Cubic norm commutes with base quadratic scalar embedding. -/
theorem sixNorm_C (d A:K)(v:B d):
    sixNorm d A (QuadraticAlgebra.C v)=QuadraticAlgebra.C (normMap d v):=by
  obtain ⟨r,a,e,h⟩:=cubic_repr d v
  rw [h]
  change sixNorm d A ⟨AdjoinRoot.mk (cubicP d) (quad r a e),0⟩=
    QuadraticAlgebra.C (normMap d (AdjoinRoot.mk (cubicP d) (quad r a e)))
  have hz:(0:B d)=AdjoinRoot.mk (cubicP d) (quad 0 0 0):=by simp [quad]
  have HRep:(⟨AdjoinRoot.mk (cubicP d) (quad r a e),0⟩:Six d A)=⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad 0 0 0)⟩:=by
    ext
    · rfl
    · exact hz
  rw [HRep,sixNorm_quad,normMap_quad]
  change N (algebraMap K (Q A) d) (algebraMap K (Q A) r) (algebraMap K (Q A) a) (algebraMap K (Q A) e)=_
  rw [N_map]
  rfl

/-- Actual tower norm transitivity follows algebraically without
    expanding the degree-six polynomial or using local reciprocity. -/
theorem actual_norm_tower (d A:K)(w:Six d A):
    normMap d (QuadraticAlgebra.norm w)=QuadraticAlgebra.norm (sixNorm d A w):=by
  have H:=congrArg (sixNorm d A) (QuadraticAlgebra.algebraMap_norm_eq_mul_star w)
  change sixNorm d A (QuadraticAlgebra.C (QuadraticAlgebra.norm w))=sixNorm d A (w*star w) at H
  rw [sixNorm_C,map_mul,sixNorm_star,←QuadraticAlgebra.algebraMap_norm_eq_mul_star] at H
  exact congrArg QuadraticAlgebra.re H

#print axioms sixNorm_C
#print axioms actual_norm_tower
end D5NormTowerMap

