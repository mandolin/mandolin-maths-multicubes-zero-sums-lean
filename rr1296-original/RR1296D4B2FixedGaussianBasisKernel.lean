import RR1296D4B2ScaledBasisLeadingTransfer
namespace RR1296D4B2FixedGaussianBasisKernel
open Matrix
variable {K:Type*}[Field K]{f n:Nat}
set_option maxHeartbeats 1200000
noncomputable def generatedBasis (S:Fin f⊕Fin 24≃Fin n)(R:Matrix (Fin f) (Fin n) K):Matrix (Fin n) (Fin 24) K:=
 fun j c=>(S.symm j).elim (fun k=> -R k (S (.inr c))) (fun k=>if k=c then 1 else 0)
lemma generatedBasis_keep (S:Fin f⊕Fin 24≃Fin n)(R:Matrix (Fin f) (Fin n) K)(j k:Fin 24):
 generatedBasis S R (S (.inr j)) k=if j=k then 1 else 0:=by simp [generatedBasis]
lemma generatedBasis_pivot (S:Fin f⊕Fin 24≃Fin n)(R:Matrix (Fin f) (Fin n) K)(j:Fin f)(k:Fin 24):
 generatedBasis S R (S (.inl j)) k= -R j (S (.inr k)):=by simp [generatedBasis]
lemma generatedBasis_reduced_kernel (S:Fin f⊕Fin 24≃Fin n)(R:Matrix (Fin f) (Fin n) K)
 (hR:∀j k,R j (S (.inl k))=if j=k then 1 else 0):
 R*generatedBasis S R=0:=by
 classical
 ext i c
 rw [Matrix.mul_apply]
 rw [←S.sum_comp (fun j:Fin n=>R i j*generatedBasis S R j c),Fintype.sum_sum_type]
 simp only [generatedBasis_pivot,generatedBasis_keep,hR]
 rw [Finset.sum_eq_single i]
 · rw [Finset.sum_eq_single c]
   · simp
   · intro j _ hj;simp [hj]
   · simp
 · intro j _ hj;simp [Ne.symm hj]
 · simp
lemma generatedBasis_source_kernel (S:Fin f⊕Fin 24≃Fin n)(F R:Matrix (Fin f) (Fin n) K)
 (hR:∀j k,R j (S (.inl k))=if j=k then 1 else 0)
 (hEq:∀v:Fin n→K,R*ᵥv=0→F*ᵥv=0):
 F*generatedBasis S R=0:=by
 have H:=generatedBasis_reduced_kernel S R hR
 ext i c
 have Hc:R*ᵥ(fun j=>generatedBasis S R j c)=0:=by
  funext k
  have h:=congrFun (congrFun H k) c
  simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct] using h
 have h:=congrFun (hEq _ Hc) i
 simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct] using h
lemma generatedBasis_elimination_kernel (S:Fin f⊕Fin 24≃Fin n)(F R:Matrix (Fin f) (Fin n) K)(E:Matrix (Fin f) (Fin f) K)
 (hRF:R=E*F)(hE:E.det≠0)
 (hR:∀j k,R j (S (.inl k))=if j=k then 1 else 0):
 F*generatedBasis S R=0:=by
 apply generatedBasis_source_kernel S F R hR
 intro v h
 rw [hRF,←Matrix.mulVec_mulVec] at h
 exact Matrix.eq_zero_of_mulVec_eq_zero hE h
#print axioms generatedBasis_reduced_kernel
#print axioms generatedBasis_elimination_kernel
end RR1296D4B2FixedGaussianBasisKernel
