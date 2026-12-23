import D5TargetSupport
import D5CubicQuadDimension
namespace D5TargetDimension
open scoped BigOperators
open D5TargetSupport D5CubicQuadProper D5CubicQuadDimension D5HyperplaneCubic D5NoPlaneDimension
variable {K:Type*}[Field K][CharZero K][Infinite K][IsAlgClosed K]
def sumFirstTwo : V K→ₗ[K]K where
  toFun x:=x 0+x 1
  map_add' x y:=by simp only [Pi.add_apply]; ring
  map_smul' a x:=by simp [Pi.smul_apply,smul_eq_mul,mul_add]

theorem same_integer_target_two_chart_dimensions
    (P:Fin 5→Int)(hP:∃i,P i≠0)(hC:∑i,P i^3=0)
    (hopp:∀i j,i≠j→P i≠0→P j≠0→P i+P j≠0):
    (∃I:V4 K→ₗ[K]V K,Function.Injective I ∧
      LinearMap.range I=LinearMap.ker (diagB (castTarget P) (castTarget P)) ∧
      ringKrullDim (MvPolynomial (Fin 4) K ⧸ Ideal.span ({chartC I,chartQ I (castTarget P)}:Set _))≤2) ∧
    (∃I:V4 K→ₗ[K]V K,Function.Injective I ∧ LinearMap.range I=LinearMap.ker (sumFirstTwo (K:=K)) ∧
      ringKrullDim (MvPolynomial (Fin 4) K ⧸ Ideal.span ({chartC I,chartQ I (castTarget P)}:Set _))≤2) := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩:=cast_three_active (K:=K) P hP hC hopp
  have h2:(2:K)≠0:=by norm_num
  have h6:(6:K)≠0:=by norm_num
  let Q:V K:=castTarget P
  obtain ⟨v,hv⟩:=q0_unit_vector Q i hi
  obtain ⟨I,hI,hR⟩:=exists_chart_hyperplane (diagB Q Q) v hv
  refine ⟨⟨I,hI,hR,?_⟩,?_⟩
  · exact actual_section_chart_dimension_le_two I Q hI (diagB Q Q) v hR hv i j k hij hik hjk hi hj hk h2 h6
  · let w:V K:=Pi.single 0 1
    have hw:sumFirstTwo w=1 := by simp [sumFirstTwo,w]
    obtain ⟨J,hJ,hRJ⟩:=exists_chart_hyperplane (sumFirstTwo (K:=K)) w hw
    exact ⟨J,hJ,hRJ,actual_section_chart_dimension_le_two J Q hJ sumFirstTwo w hRJ hw i j k hij hik hjk hi hj hk h2 h6⟩

#print axioms same_integer_target_two_chart_dimensions
end D5TargetDimension
