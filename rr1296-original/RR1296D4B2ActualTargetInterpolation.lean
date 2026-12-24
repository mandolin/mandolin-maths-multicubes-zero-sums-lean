import RR1296D4AProjectionRootClassification
namespace RR1296D4B2ActualTargetInterpolation
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def targetP : K[X] := X+45*X^2+1080*X^3+14580*X^4+104976*X^5+314928*X^6
theorem targetP_identity : (108:K[X])*targetP=((1:K[X])+18*X)^6-1 := by unfold targetP; ring
theorem targetP_derivative : (targetP : K[X]).derivative=(1+18*X)^5 := by
  unfold targetP
  simp [derivative_add,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,C_ofNat]
  ring
theorem targetP_eval_zero : (targetP : K[X]).eval 0=0 := by simp [targetP]
theorem targetP_derivative_zero : (targetP : K[X]).derivative.eval 0=1 := by rw [targetP_derivative]; simp
theorem original_projective_target_to_polynomial_identity (H S Z t y : K)
    (hs : S=H*(1+18*t)) (hz : Z=3*H^2*y) :
    (4*Z^3-S^6+H^6)=108*H^6*(y^3-(targetP : K[X]).eval t) := by
  have h := congrArg (eval t : K[X]→K) (targetP_identity (K:=K))
  simp only [eval_mul,eval_sub,eval_add,eval_pow,eval_ofNat,eval_one,eval_X] at h
  rw [hs,hz]
  linear_combination H^6*h
theorem prescribed_good_root (K : Type*) [Field K] [NeZero (2:K)] [NeZero (3:K)]
    (t y : K) (hy : y^3=(targetP : K[X]).eval t) :
    ∃ d : K, 3*y^2*d≠(1+18*t)^5 := by
  by_cases hy0 : y=0
  · use 0
    have H := congrArg (eval t : K[X]→K) (targetP_identity (K:=K))
    simp only [eval_mul,eval_sub,eval_add,eval_pow,eval_ofNat,eval_one,eval_X] at H
    rw [←hy,hy0,zero_pow (by decide : 3≠0),mul_zero] at H
    have h6 : (1+18*t)^6=1 := by linear_combination -H
    have ht : 1+18*t≠0 := by intro e; rw [e] at h6; norm_num at h6
    simpa [hy0] using (Ne.symm (pow_ne_zero 5 ht))
  · by_cases h0 : (1+18*t)^5=0
    · use 1
      rw [h0,mul_one]
      exact mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 hy0)
    · exact ⟨0,by simpa using Ne.symm h0⟩
noncomputable def prescribedMonic (t y d : K) : K[X] := X^11+C (d-11*t^10)*X+C (y-t^11-(d-11*t^10)*t)
theorem prescribedMonic_eval (t y d : K) : (prescribedMonic t y d).eval t=y := by simp [prescribedMonic]
theorem prescribedMonic_derivative (t y d : K) : (prescribedMonic t y d).derivative.eval t=d := by
  simp [prescribedMonic,derivative_add,derivative_mul,derivative_pow,derivative_X]
theorem prescribedMonic_simple_root (K : Type*) [Field K] [NeZero (2:K)] [NeZero (3:K)]
    (t y : K) (hy : y^3=(targetP : K[X]).eval t) : ∃ g : K[X],
      g.eval t=y ∧ (g^3-targetP).eval t=0 ∧ (g^3-targetP).derivative.eval t≠0 := by
  obtain ⟨d,hd⟩ := prescribed_good_root K t y hy
  refine ⟨prescribedMonic t y d,prescribedMonic_eval t y d,?_,?_⟩
  · simp [hy,prescribedMonic_eval]
  · rw [derivative_sub,derivative_pow,targetP_derivative]
    simp only [eval_sub,eval_mul,eval_pow,eval_ofNat,eval_add,eval_one,eval_X,prescribedMonic_eval,prescribedMonic_derivative]
    simpa [eval_C] using sub_ne_zero.mpr hd
#print axioms original_projective_target_to_polynomial_identity
#print axioms prescribedMonic_simple_root
end RR1296D4B2ActualTargetInterpolation




