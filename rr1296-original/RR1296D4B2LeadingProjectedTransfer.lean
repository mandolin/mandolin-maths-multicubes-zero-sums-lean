import RR1296D4B2GeneralActualRawKernel
namespace RR1296D4B2LeadingProjectedTransfer
open Matrix AtlasD6SourceCell
variable {K:Type*}[Field K]{n f:Nat}
set_option maxHeartbeats 1200000
lemma leading_projection_nonzero (C:ColumnLayout)(F:Matrix (Fin f) (Fin n) K)(V:Matrix (Fin 18) (Fin n) K)
 (B:Matrix (Fin n) (Fin 24) K)(tail:Fin 6→Fin n)
 (hFB:F*B=0)(hB:Function.Injective B.mulVec)
 (hTail:∀j k,B (tail j) (C (.inl k))=0)
 (hfull:∀v:Fin n→K,F*ᵥv=0→V*ᵥv=0→(∀j,v (tail j)=0)→v=0):
 (leftGeneral C (V*B)).det≠0:=by
 classical
 let M:=leftGeneral C (V*B)
 have hker:∀x:Fin 18→K,M*ᵥx=0→x=0:=by
  intro x hx
  let a:Fin 24→K:=viaGeneral C (Sum.elim x (fun _=>0))
  let v:=B*ᵥa
  have hf:F*ᵥv=0:=by
   rw [show v=B*ᵥa from rfl,Matrix.mulVec_mulVec,hFB,Matrix.zero_mulVec]
  have hv:V*ᵥv=0:=by
   rw [show v=B*ᵥa from rfl,Matrix.mulVec_mulVec]
   funext i
   change ((V*B)*ᵥa) i=0
   rw [column_transport_general C (V*B) (Sum.elim x (fun _=>0)) i]
   have H:=congrFun hx i
   unfold Matrix.mulVec dotProduct at *
   rw [Fintype.sum_sum_type]
   simpa [D6Tag1RealCenteredKernel.projected,M,leftGeneral,rightGeneral] using H
  have ht:∀j,v (tail j)=0:=by
   intro j
   unfold v Matrix.mulVec dotProduct
   rw [←Equiv.sum_comp C]
   rw [Fintype.sum_sum_type]
   simp [a,viaGeneral,hTail]
  have hz:=hfull v hf hv ht
  have ha:a=0:=hB (by rw [←show v=B*ᵥa from rfl,hz,Matrix.mulVec_zero])
  funext j
  have H:=congrFun ha (C (.inl j))
  simpa [a,viaGeneral] using H
 have hinj:Function.Injective M.mulVec:=by
  intro x y hxy
  have H:M*ᵥ(x-y)=0:=by rw [Matrix.mulVec_sub,hxy,sub_self]
  exact sub_eq_zero.mp (hker _ H)
 exact (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj) |>.ne_zero
#print axioms leading_projection_nonzero
end RR1296D4B2LeadingProjectedTransfer


