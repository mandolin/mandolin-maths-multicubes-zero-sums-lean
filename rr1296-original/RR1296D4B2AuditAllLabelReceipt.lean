import RR1296D4B2AuditUnifiedPackedReceipt
import RR1296D4B2AuditLabelRankBoundary
namespace RR1296D4B2AuditAllLabelReceipt
open Multicubes RR1296D4B2AuditUnifiedPackedReceipt RR1296D4B2AuditLabelRankBoundary RR1296D4B2AuditPLUPlanIndices RR1296D4B2AuditPLUPlanCertificate RR1296D4B2AuditPLUTrace RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualGeneralLabelShape RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel
def LabelReceipt (b:RRLabel):Prop:=
 nfix b=0 ∨ ∃hf:0<nfix b,∃d:PackedLabelData b,
 FullChecks b (2^45) 100049 hf (width_pos b) (fixed_width b) d
variable {K:Type*}[Field K][CharZero K]
theorem any_label_receipt_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)(b:RRLabel)(h:LabelReceipt b):
 ∃ S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b),∃R piv done,
  FirstSourceScan (frozenRawMatrix b) R piv done ∧ piv.length=nfix b ∧
  (∀a c:Fin 24,a.val<c.val→(S (.inr a)).val<(S (.inr c)).val) ∧
  (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel b)
   (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel b)))
   (fun j=>GammaActualFixedBasis.fixedEval u i
    (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel b))
     (sourceLabelBasis b (sourceRawBasis S R))) j c)):=by
 rcases h with hz|⟨hf,d,hd⟩
 · obtain ⟨S,R,hS,hKeep,hRows⟩:=zero_fixed_source_T u i hu hi x y b hz
   refine ⟨S,R,[],[],hS,by simpa using hz.symm,?_,hRows⟩
   intro a c hlt;simpa only [hKeep] using hlt
 · obtain ⟨S,R,hS,hKeep,hSorted,hRows⟩:=unified_packed_T u i hu hi x y b (2^45) 100049 hf (width_pos b) (fixed_width b) d (by decide) (universal_radix_bound b) hd
   exact ⟨S,R,_,_,hS,by simp,hSorted,hRows⟩
#print axioms any_label_receipt_T
end RR1296D4B2AuditAllLabelReceipt

