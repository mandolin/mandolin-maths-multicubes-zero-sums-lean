import D5PadicSplitFull
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.FieldTheory.Finite.GaloisField
namespace D5FiniteQuadNorm
open QuadraticAlgebra
variable {K:Type*}[Field K][Finite K]

/-- Norm of actual quadratic regular multiplication is surjective over
    finite fields of odd characteristic at every nonzero quadratic
    coefficient. Split case explicit; nonsplit uses the proven finite
    field norm theorem for the actual quadratic field. -/
theorem finite_quad_norm (a b:K)(ha:a≠0)(h2:(2:K)≠0):
    ∃ r s:K,r^2+a*s^2=b:=by
  by_cases H:∃ j:K,j^2= -a
  · obtain ⟨j,hj⟩:=H
    have hj0:j≠0:=by intro hz; rw [hz,zero_pow (by decide:2≠0)] at hj; exact ha (neg_eq_zero.mp hj.symm)
    let r:=(b+1)/2
    let s:=(b-1)/(2*j)
    refine ⟨r,s,?_⟩
    have H1:r+j*s=b:=by unfold r s;field_simp;ring
    have H2:r-j*s=1:=by unfold r s;field_simp;ring
    have H3:(r+j*s)*(r-j*s)=b:=by rw [H1,H2,mul_one]
    linear_combination H3+s^2*hj
  · letI : Fact (∀ x:K,x^2≠ -a+(0:K)*x) := ⟨by
      intro x hx
      apply H
      exact ⟨x,by simpa only [zero_mul,add_zero] using hx⟩⟩
    let Q:=QuadraticAlgebra K (-a) 0
    letI : Finite Q:=Finite.of_injective (fun z:Q=>(z.re,z.im)) (by
      intro x y Hxy
      ext
      · exact congrArg Prod.fst Hxy
      · exact congrArg Prod.snd Hxy)
    obtain ⟨z,hz⟩:=FiniteField.norm_surjective K Q b
    have Hnorm:Algebra.norm K z=QuadraticAlgebra.norm z:=by
      change (DistribSMul.toLinearMap K Q z).det=_
      exact det_toLinearMap_eq_norm z
    rw [Hnorm,norm_def] at hz
    refine ⟨z.re,z.im,?_⟩
    linear_combination hz

#print axioms finite_quad_norm
end D5FiniteQuadNorm
