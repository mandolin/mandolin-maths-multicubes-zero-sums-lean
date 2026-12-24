import RR1296D4B2ActualGaussianTrace
import RR1296D4B2FixedGaussianBasisKernel
import RR1296D4B2GeneralIntegralBasisScale
namespace RR1296D4B2ActualGaussianTraceBasis
open Matrix RR1296D4B2ActualGaussianTrace RR1296D4B2FixedGaussianBasisKernel RR1296D4B2GeneralIntegralBasisScale
variable {K:Type*}[Field K]{f n:Nat}
set_option maxHeartbeats 1000000
lemma trace_basis (S:Fin f⊕Fin 24≃Fin n)(F R:Matrix (Fin f) (Fin n) K)(piv:List (Fin n))
 (h:Trace F R piv)(hlen:piv.length=f)
 (hs:∀k:Fin f,S (.inl k)=piv[k.val]'(by omega)):
 F*generatedBasis S R=0:=by
 apply generatedBasis_source_kernel S F R
 · intro j k
   rw [hs k]
   have H:=trace_identity F R piv h ⟨k.val,by omega⟩ j
   simpa [Fin.ext_iff] using H
 · intro v hv
   exact (trace_kernel F R piv h v).mp hv
lemma trace_scaled_basis (S:Fin f⊕Fin 24≃Fin n)(F R:Matrix (Fin f) (Fin n) K)(piv:List (Fin n))
 (h:Trace F R piv)(hlen:piv.length=f)
 (hs:∀k:Fin f,S (.inl k)=piv[k.val]'(by omega))
 (m:Fin n→Nat×Nat)(h2:(2:K)≠0)(rs:Fin f→K)(cs:Fin 24→K):
 integralF m rs F*integralB m cs (generatedBasis S R)=0:=by
 exact integral_source_kernel m h2 rs cs F _ (trace_basis S F R piv h hlen hs)
#print axioms trace_basis
#print axioms trace_scaled_basis
end RR1296D4B2ActualGaussianTraceBasis
