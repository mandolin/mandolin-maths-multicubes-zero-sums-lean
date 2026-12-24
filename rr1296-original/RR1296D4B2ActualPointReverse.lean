import RR1296D4B2ActualRawWitnessCompleteStart
namespace RR1296D4B2ActualPointReverse
open GammaActualRawAST.Cof137
variable {K:Type*} [Field K]
/-- Exact original pointCoors from Cofactor137, at specialized c=1,d=0.
    μ/lm are the actual old coefficient contractions, times 16 in source. -/
theorem actual_point_same_q (r : K) (v:Block K) (mu sig lm lam t A B b C d:K)
    (hP:r*v.P=A*b) (hZ:r*v.Z=d*b^3) (hY:v.Y=C)
    (hmu:16*mu=lam*t) (hlm:16*lm=lam) :
    pointCoors r v 0 mu sig lm=(lam*(A*b*t),lam*C,lam*(d*b^3*t)) := by
  unfold pointCoors
  have h1:16*(r*v.P*mu-0*v.L*sig)=lam*(A*b*t) := by rw [zero_mul,zero_mul,sub_zero,mul_comm 16 _,mul_assoc,show mu*16=16*mu by ring,hmu,hP];ring
  have h2:16*(v.Y*lm)=lam*C := by rw [show 16*(v.Y*lm)=v.Y*(16*lm) by ring,hlm,hY];ring
  have h3:16*(r*v.Z*mu-0*v.N*sig)=lam*(d*b^3*t) := by rw [zero_mul,zero_mul,sub_zero,mul_comm 16 _,mul_assoc,show mu*16=16*mu by ring,hmu,hZ];ring
  rw [h1,h2,h3]
theorem actual_point_affine_reverse (lam t A B b C d:K)
    (hlam:lam≠0) (ht:t≠0) (hb:b≠0) (hd:d≠0) (htd:t^2=d) (hB:B=d*b^2) :
    lam*(d*b^3*t)≠0 ∧
    (lam*(A*b*t))/(lam*(d*b^3*t))=A/B ∧ (lam*C)/(lam*(d*b^3*t))=C/(b*t)^3 := by
  refine ⟨mul_ne_zero hlam (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hb)) ht),?_,?_⟩
  · rw [hB];field_simp
  · rw [←htd];field_simp
#print axioms actual_point_same_q
#print axioms actual_point_affine_reverse
end RR1296D4B2ActualPointReverse

