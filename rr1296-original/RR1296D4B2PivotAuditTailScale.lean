import RR1296D4B2ActualGaussianPivotStep
namespace RR1296D4B2PivotAuditTailScale
open Matrix RR1296D4B2ActualGaussianPivotStep
variable {K:Type*}[Field K] {f n:Nat}
def auditStep (A:Matrix (Fin f) (Fin n) K)(t k:Fin f)(j:Fin n):Matrix (Fin f) (Fin n) K:=
 let B:=swapRows A t k
 fun r c=>if t<r then B t j*B r c-B r j*B t c else B r c
lemma swap_tail (t k r:Fin f)(hk:t≤k)(hr:t≤r):t≤Equiv.swap t k r:=by
 by_cases hrt:r=t
 · subst r;simpa using hk
 · by_cases hrk:r=k
   · subst r;simp
   · simpa [Equiv.swap_apply_of_ne_of_ne hrt hrk] using hr
lemma normalized_swapped_tail (M:Matrix (Fin f) (Fin n) K)(t k r:Fin f)(j c:Fin n)(hr:t<r):
 pivotStep M t k j r c=swapRows M t k r c-swapRows M t k r j*((swapRows M t k t j)⁻¹*swapRows M t k t c):=by
 have hne:r≠t:=Ne.symm (ne_of_lt hr)
 simp [pivotStep,clearColumn,scaleRow,hne]
lemma audit_tail_one_step (A M:Matrix (Fin f) (Fin n) K)(t k:Fin f)(j:Fin n)(scale:K)
 (hk:t≤k)(hs:∀r:Fin f,t≤r→∀c:Fin n,A r c=scale*M r c)
 (hp:M k j≠0)(r:Fin f)(hr:t<r)(c:Fin n):
 auditStep A t k j r c=(scale^2*M k j)*pivotStep M t k j r c:=by
 have hS:∀r:Fin f,t≤r→∀c:Fin n,swapRows A t k r c=scale*swapRows M t k r c:=by
  intro r hr c
  exact hs _ (swap_tail t k r hk hr) c
 have hP:swapRows M t k t j=M k j:=by simp[swapRows]
 rw [normalized_swapped_tail M t k r j c hr]
 unfold auditStep
 rw [if_pos hr,hS t (le_refl _) j,hS r (le_of_lt hr) c,hS r (le_of_lt hr) j,hS t (le_refl _) c,hP]
 field_simp [hp]
lemma audit_zero_iff (A M:Matrix (Fin f) (Fin n) K)(t:Fin f)(s:K)(hs:s≠0)
 (h:∀r:Fin f,t≤r→∀j:Fin n,A r j=s*M r j)(r:Fin f)(hr:t≤r)(j:Fin n):
 A r j=0↔M r j=0:=by rw [h r hr j,mul_eq_zero];simp [hs]
lemma audit_next_scale_ne_zero (s p:K)(hs:s≠0)(hp:p≠0):s^2*p≠0:=mul_ne_zero (pow_ne_zero _ hs) hp
#print axioms swap_tail
#print axioms audit_tail_one_step
#print axioms audit_zero_iff
#print axioms audit_next_scale_ne_zero
end RR1296D4B2PivotAuditTailScale

