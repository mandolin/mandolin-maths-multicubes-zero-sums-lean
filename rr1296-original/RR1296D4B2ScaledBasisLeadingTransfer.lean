import RR1296D4B2FullLeadingZero
import RR1296D4B2LeadingProjectedTransfer
import RR1296D4B2GeneralIntegralBasisScale
namespace RR1296D4B2ScaledBasisLeadingTransfer
open Matrix AtlasD6SourceCell RR1296D4B2GeneralIntegralBasisScale RR1296D4B2FullLeadingZero RR1296D4B2LeadingProjectedTransfer
variable {K:Type*}[Field K]{n f:Nat}
set_option maxHeartbeats 1200000
lemma scaled_basis_injective (m:Fin n→Nat×Nat)(h2:(2:K)≠0)(cs:Fin 24→K)(hcs:∀j,cs j≠0)
 (B:Matrix (Fin n) (Fin 24) K)(keep:Fin 24↪Fin n)(hk:∀j k,B (keep j) k=if j=k then 1 else 0):
 Function.Injective (integralB m cs B).mulVec:=by
 intro x y h
 funext j
 rw [integral_source_kept_recovery m h2 cs hcs B keep hk x j,
  integral_source_kept_recovery m h2 cs hcs B keep hk y j,h]
lemma source_scaled_leading_transfer (m:Fin n→Nat×Nat)(h2:(2:K)≠0)(rs:Fin f→K)(cs:Fin 24→K)(hcs:∀j,cs j≠0)
 (C:ColumnLayout)(S:(Fin f⊕Fin 18)⊕Fin 6≃Fin n)
 (F:Matrix (Fin f) (Fin n) K)(V:Matrix (Fin 18) (Fin n) K)(B:Matrix (Fin n) (Fin 24) K)
 (keep:Fin 24↪Fin n)(hk:∀j k,B (keep j) k=if j=k then 1 else 0)
 (hTail:∀j,keep (C (.inr j))=S (.inr j))(hFB:F*B=0)
 (hdet:((fullRows (integralF m rs F) V).submatrix id (fun j=>S (.inl j))).det≠0):
 (leftGeneral C (V*integralB m cs B)).det≠0:=by
 apply leading_projection_nonzero C (integralF m rs F) V (integralB m cs B) (fun j=>S (.inr j))
 · exact integral_source_kernel m h2 rs cs F B hFB
 · exact scaled_basis_injective m h2 cs hcs B keep hk
 · intro j k
   have hn:C (.inr j)≠C (.inl k):=by simp
   simp [integralB,←hTail j,hk,hn]
 · exact full_leading_zero (integralF m rs F) V S hdet
#print axioms scaled_basis_injective
#print axioms source_scaled_leading_transfer
end RR1296D4B2ScaledBasisLeadingTransfer
