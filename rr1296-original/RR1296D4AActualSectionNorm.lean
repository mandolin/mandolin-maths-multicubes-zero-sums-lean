import RR1296D3GuardedDegreeNine
namespace RR1296D4AActualSectionNorm
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualPointStalk RR1296D3Bridge
variable {K : Type*} [Field K] [CharZero K]
noncomputable def sectionNorm (p : ActualAffine K) : Polynomial K :=
  let a := normalEquiv p
  (a 0)^3 + (a 1)^3*rrBottom + (a 2)^3*rrBottom^2 - 3*a 0*a 1*a 2*rrBottom
theorem cubic_norm_factor (A B C z : K) :
    A^3+(B*z)^3+(C*z^2)^3-3*A*(B*z)*(C*z^2) =
      (A+B*z+C*z^2)*(A^2+(B*z)^2+(C*z^2)^2-A*B*z-A*C*z^2-B*C*z^3) := by ring
theorem section_norm_eval_zero (p : ActualAffine K) (s z : K) (hz : z^3=rrBottom.eval s)
    (h : (normalEquiv p 0).eval s+(normalEquiv p 1).eval s*z+(normalEquiv p 2).eval s*z^2=0) :
    (sectionNorm p).eval s=0 := by
  unfold sectionNorm
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat]
  rw [←hz]
  have H := cubic_norm_factor ((normalEquiv p 0).eval s) ((normalEquiv p 1).eval s) ((normalEquiv p 2).eval s) z
  rw [h,zero_mul] at H
  linear_combination H
theorem cubic_norm_split (A b c w : K) (hw : w^2+w+1=0) :
    A^3+b^3+c^3-3*A*b*c =
      (A+b+c)*(A+b*w+c*w^2)*(A+b*w^2+c*w) := by
  have h3 : w^3=1 := by linear_combination (w-1)*hw
  have h4 : w^4=w := by rw [show (4:Nat)=3+1 by decide,pow_add,h3,pow_one,one_mul]
  have hs : w+w^2= -1 := by linear_combination hw
  have hp : (A+b*w+c*w^2)*(A+b*w^2+c*w)=A^2+b^2+c^2-A*b-A*c-b*c := by
    calc
      _ = A^2+A*(b+c)*(w+w^2)+(b^2+c^2)*w^3+b*c*(w^2+w^4) := by ring
      _ = _ := by rw [h3,h4,show w^2+w=w+w^2 by ring,hs]; ring
  symm
  rw [mul_assoc,hp]
  ring
theorem section_norm_eval_split (p : ActualAffine K) (s z w : K)
    (hz : z^3=rrBottom.eval s) (hw : w^2+w+1=0) :
    (sectionNorm p).eval s =
      ((normalEquiv p 0).eval s+(normalEquiv p 1).eval s*z+(normalEquiv p 2).eval s*z^2) *
      ((normalEquiv p 0).eval s+(normalEquiv p 1).eval s*(w*z)+(normalEquiv p 2).eval s*(w*z)^2) *
      ((normalEquiv p 0).eval s+(normalEquiv p 1).eval s*(w^2*z)+(normalEquiv p 2).eval s*(w^2*z)^2) := by
  unfold sectionNorm
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat]
  rw [←hz]
  have h3 : w^3=1 := by linear_combination (w-1)*hw
  have h4 : w^4=w := by rw [show (4:Nat)=3+1 by decide,pow_add,h3,pow_one,one_mul]
  calc
    _ = _ := by
      have H := cubic_norm_split ((normalEquiv p 0).eval s) ((normalEquiv p 1).eval s*z) ((normalEquiv p 2).eval s*z^2) w hw
      rw [show (w^2*z)^2=w^4*z^2 by ring,h4]
      linear_combination H
#print axioms cubic_norm_factor
#print axioms section_norm_eval_zero
#print axioms section_norm_eval_split
end RR1296D4AActualSectionNorm



