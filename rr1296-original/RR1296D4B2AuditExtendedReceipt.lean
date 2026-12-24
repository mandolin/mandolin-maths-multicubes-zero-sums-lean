import RR1296D4B2AuditUnifiedProbeReceipt
import RR1296D4B2AuditSixKnownReceipts
import RR1296D4B2AuditLabelRankBoundary
namespace RR1296D4B2AuditExtendedReceipt
open RR1296D4B2AuditUnifiedProbeReceipt RR1296D4B2AuditAllLabelReceipt RR1296D4B2AuditSixKnownReceipts RR1296D4B2AuditLinearBatch RR1296D4B2AuditLabelEnumeration
open Multicubes RR1296D4B2AuditUnifiedPackedReceipt RR1296D4B2AuditLabelRankBoundary RR1296D4B2AuditPLUPlanIndices RR1296D4B2AuditPLUPlanCertificate RR1296D4B2AuditPLUTrace RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualGeneralLabelShape RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel
def ExtendedReceipt (b:RRLabel):Prop:=
 LabelReceipt b ∨ ∃hf:0<nfix b,∃d:PackedLabelData b,
 ProbeChecks b (2^45) 100049 hf (width_pos b) (fixed_width b) d
variable {K:Type*}[Field K][CharZero K]
theorem any_label_receipt_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)(b:RRLabel)(h:ExtendedReceipt b):
 ∃ S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b),∃R piv done,
  FirstSourceScan (frozenRawMatrix b) R piv done ∧ piv.length=nfix b ∧
  (∀a c:Fin 24,a.val<c.val→(S (.inr a)).val<(S (.inr c)).val) ∧
  (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel b)
   (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel b)))
   (fun j=>GammaActualFixedBasis.fixedEval u i
    (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel b))
     (sourceLabelBasis b (sourceRawBasis S R))) j c)):=by
 rcases h with ho|⟨hf,d,hd⟩
 · exact RR1296D4B2AuditAllLabelReceipt.any_label_receipt_T u i hu hi x y b ho
 · obtain ⟨S,R,hS,hKeep,hSorted,hRows⟩:=RR1296D4B2AuditUnifiedProbeReceipt.unified_packed_T u i hu hi x y b (2^45) 100049 hf (width_pos b) (fixed_width b) d (by decide) (universal_radix_bound b) hd
   exact ⟨S,R,_,_,hS,by simp,hSorted,hRows⟩
theorem extended_full_from_remaining (h:∀k:Fin 1296,k.val∉knownIds→ExtendedReceipt (labelLinear k)):∀b:RRLabel,ExtendedReceipt b:=by
 intro b
 let m:Fin 16:=(labelIndex b).1
 let t:Fin 81:=(labelIndex b).2
 let k:Fin 1296:=⟨m.val*81+t.val,by have hm:=m.isLt;have ht:=t.isLt;omega⟩
 have hk:labelLinear k=b:=(labelLinear_pair m t).trans (labelAt_index b)
 rw [←hk]
 by_cases hb:k.val∈knownIds
 · exact Or.inl (known_receipts k hb)
 · exact h k hb
#print axioms any_label_receipt_T
#print axioms extended_full_from_remaining
end RR1296D4B2AuditExtendedReceipt



