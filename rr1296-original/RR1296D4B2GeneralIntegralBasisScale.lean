import RR1296D4B2GeneralPhysicalKernelCenter
namespace RR1296D4B2GeneralIntegralBasisScale
open Matrix
variable {K:Type*}[Field K]{n nfix:Nat}
set_option maxHeartbeats 1000000
def sourceW (m:Fin n→Nat×Nat)(j:Fin n):K:=(2:K)^(m j).1*32^(m j).2
lemma sourceW_nonzero (m:Fin n→Nat×Nat)(h2:(2:K)≠0)(j:Fin n):(sourceW m j:K)≠0:=by
 have h32:(32:K)≠0:=by
  have h:(32:K)=(2:K)^5:=by norm_num
  rw [h];exact pow_ne_zero _ h2
 exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h32)
noncomputable def integralF (m:Fin n→Nat×Nat)(rs:Fin nfix→K)(F:Matrix (Fin nfix) (Fin n) K):Matrix (Fin nfix) (Fin n) K:=
 fun i j=>rs i*F i j*sourceW m j
noncomputable def integralB (m:Fin n→Nat×Nat)(cs:Fin 24→K)(B:Matrix (Fin n) (Fin 24) K):Matrix (Fin n) (Fin 24) K:=
 fun j c=>B j c*cs c/sourceW m j
lemma integral_source_product (m:Fin n→Nat×Nat)(h2:(2:K)≠0)(rs:Fin nfix→K)(cs:Fin 24→K)
 (F:Matrix (Fin nfix) (Fin n) K)(B:Matrix (Fin n) (Fin 24) K)(i:Fin nfix)(c:Fin 24):
 (integralF m rs F*integralB m cs B) i c=rs i*(F*B) i c*cs c:=by
 classical
 simp only [Matrix.mul_apply,integralF,integralB,Finset.mul_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j _
 field_simp [sourceW_nonzero m h2 j] <;> ring
lemma integral_source_kernel (m:Fin n→Nat×Nat)(h2:(2:K)≠0)(rs:Fin nfix→K)(cs:Fin 24→K)
 (F:Matrix (Fin nfix) (Fin n) K)(B:Matrix (Fin n) (Fin 24) K)(h:F*B=0):
 integralF m rs F*integralB m cs B=0:=by
 ext i c;rw [integral_source_product m h2, h];simp
lemma integral_source_kept_recovery (m:Fin n→Nat×Nat)(h2:(2:K)≠0)(cs:Fin 24→K)(hcs:∀c,cs c≠0)
 (B:Matrix (Fin n) (Fin 24) K)(keep:Fin 24↪Fin n)(hk:∀k c,B (keep k) c=if k=c then 1 else 0)
 (a:Fin 24→K)(k:Fin 24):
 a k=(sourceW m (keep k)/cs k)*((integralB m cs B)*ᵥa) (keep k):=by
 classical
 have H:((integralB m cs B)*ᵥa) (keep k)=cs k/sourceW m (keep k)*a k:=by
  simp only [Matrix.mulVec,dotProduct,integralB,hk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk;simp [Ne.symm hbk]
  · simp
 rw [H]
 field_simp [hcs k,sourceW_nonzero m h2 (keep k)] <;> ring
lemma integral_source_original_goal (m:Fin n→Nat×Nat)(cs:Fin 24→K)(hcs:∀c,cs c≠0)
 (B:Matrix (Fin n) (Fin 24) K)(a:Fin 24→K)(j:Fin n):
 ((integralB m cs B)*ᵥ(fun k=>a k/cs k)) j=(B*ᵥa) j/sourceW m j:=by
 classical
 simp only [Matrix.mulVec,dotProduct,integralB,div_eq_mul_inv,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro k _
 by_cases hW:(sourceW m j:K)=0
 · simp [hW]
 · field_simp [hcs k,hW] <;> ring
#print axioms integral_source_original_goal
#print axioms integral_source_kernel
#print axioms integral_source_kept_recovery
end RR1296D4B2GeneralIntegralBasisScale


