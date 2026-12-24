import RR1296D4B2AdjugateTopCriterion
namespace RR1296D4B2ActualAdjResidue
open Matrix RR1296D4B2AdjugateTopCriterion
open scoped BigOperators
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
/-- The actual same-q degree-one factor means all kernel vectors are multiples
    of the same idempotent. No random choice of adjugate column is required. -/
theorem adjugate_one_nonzero_degree_one (A : Matrix ι ι K) (b E : ι→K)
    (phi chi : (ι→K)→ₗ[K]K) (hd : A.det=0)
    (hphi : ∀ x,phi (A*ᵥx)=0) (hb:phi b=1) (hE:phi E=1)
    (hker : ∀ x,A*ᵥx=0→∃ c : K,x=c • E) (hchi:chi E≠0) :
    ∃ c : K,c≠0 ∧ A.adjugate*ᵥb=c • E ∧ chi (A.adjugate*ᵥb)≠0 := by
  have hEn : E≠0 := by
    intro h
    rw [h,map_zero] at hE
    exact zero_ne_one hE
  have hj : ∃ j,E j≠0 := by
    by_contra! h
    exact hEn (funext h)
  obtain ⟨j,hj⟩ := hj
  have hc : (A.adjugate*ᵥb) j≠0 := top_adjugate_nonzero_of_eval_kernel A b j phi hphi hb (by
    intro y hy hyj
    obtain ⟨c,rfl⟩:=hker y hy
    have c0 : c=0 := (mul_eq_zero.mp (show c*E j=0 from hyj)).resolve_right hj
    simp [c0])
  have H : A*ᵥ(A.adjugate*ᵥb)=0 := by rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,hd,zero_smul,Matrix.zero_mulVec]
  obtain ⟨c,hcE⟩ := hker _ H
  have cn : c≠0 := by intro z; rw [hcE,z,zero_smul] at hc; exact hc rfl
  exact ⟨c,cn,hcE,by rw [hcE,map_smul,smul_eq_mul];exact mul_ne_zero cn hchi⟩
#print axioms adjugate_one_nonzero_degree_one
end RR1296D4B2ActualAdjResidue
