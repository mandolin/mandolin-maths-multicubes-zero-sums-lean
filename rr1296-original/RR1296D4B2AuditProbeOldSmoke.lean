import RR1296D4B2AuditExtendedBatchMerge
import RR1296D4B2ReceiptBatch688To690
namespace RR1296D4B2AuditProbeOldSmoke
open Multicubes RR1296D4B2AuditUnifiedPackedReceipt RR1296D4B2AuditUnifiedProbeReceipt RR1296D4B2AuditPackedProbeInterface RR1296D4B2AuditPLUPlanIndices RR1296D4B2AuditPLUPlanCertificate RR1296D4B2AuditAllLabelReceipt RR1296D4B2AuditExtendedReceipt RR1296D4B2AuditExtendedBatchMerge RR1296D4B2AuditLinearBatch RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel
lemma old_to_probe (b:RRLabel)(B p:Nat)(hf:0<nfix b)(hn:0<rankWidth b)(hw:nfix b+24=rankWidth b)(d:PackedLabelData b)
 (h:FullChecks b B p hf hn hw d):ProbeChecks b B p hf hn hw d:=by
 rcases h with ⟨pl,pr,hplan,hl,⟨hA,hC,hAl,hCu,hcheck⟩,ql,qr,sl,sr,sorted⟩
 have hf':nfix b-1<nfix b:=by omega
 have hlast:=hplan.1 ⟨nfix b-1,hf'⟩
 have hm:nextCol d.J (nfix b)≤rankWidth b:=by
  rw [nextCol,if_neg (by omega)]
  exact Nat.succ_le_of_lt hlast
 exact ⟨pl,pr,hplan,hl,hm,⟨hA,fun c _=>hC c,hAl,fun c _=>hCu c,fun r c _=>hcheck r c⟩,ql,qr,sl,sr,sorted⟩
open RR1296D4B2ReceiptBatch688To690
theorem probe688:ExtendedReceipt L688.b:=Or.inr ⟨L688.hf,L688.d,old_to_probe _ _ _ _ _ _ _ L688.checked⟩
theorem probe689:ExtendedReceipt L689.b:=Or.inr ⟨L689.hf,L689.d,old_to_probe _ _ _ _ _ _ _ L689.checked⟩
theorem proof_only_probe_range (k:Fin 2):ExtendedReceipt (labelLinear (batchIndex 688 2 (by decide) k)):=by
 fin_cases k
 · exact probe688
 · exact probe689
def oldBlock:ExtendedBlock:=⟨688,2,by decide,fun k=>Or.inl (range_receipts k)⟩
def probeBlock:ExtendedBlock:=⟨688,2,by decide,proof_only_probe_range⟩
theorem old688:ExtendedReceipt (labelLinear 688):=block_receipt oldBlock 688 (by decide)
theorem probe689ViaBlock:ExtendedReceipt (labelLinear 689):=block_receipt probeBlock 689 (by decide)
#print axioms old_to_probe
#print axioms proof_only_probe_range
#print axioms old688
#print axioms probe689ViaBlock
end RR1296D4B2AuditProbeOldSmoke
