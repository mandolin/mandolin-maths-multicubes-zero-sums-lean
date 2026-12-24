import RR1296D4B2AuditExtendedReceipt
namespace RR1296D4B2AuditExtendedBatchMerge
open RR1296D4B2AuditExtendedReceipt
open Multicubes RR1296D4B2AuditAllLabelReceipt RR1296D4B2AuditLinearBatch RR1296D4B2AuditSixKnownReceipts
structure ExtendedBlock where
 start : Nat
 len : Nat
 bounded : start+len≤1296
 receipts : ∀k:Fin len,ExtendedReceipt (labelLinear (batchIndex start len bounded k))
def covers (r:ExtendedBlock)(k:Fin 1296):Bool:=decide (r.start≤k.val ∧ k.val<r.start+r.len)
theorem block_receipt (r:ExtendedBlock)(k:Fin 1296)(h:covers r k=true):ExtendedReceipt (labelLinear k):=by
 have H:r.start≤k.val ∧ k.val<r.start+r.len:=of_decide_eq_true h
 let j:Fin r.len:=⟨k.val-r.start,by omega⟩
 have E:batchIndex r.start r.len r.bounded j=k:=by
  apply Fin.ext
  change r.start+(k.val-r.start)=k.val
  omega
 have G:=r.receipts j
 rwa [E] at G
theorem full_from_blocks (blocks:List ExtendedBlock)
 (h:∀k:Fin 1296,k.val∉knownIds→blocks.any (fun r=>covers r k)=true):∀b:RRLabel,ExtendedReceipt b:=by
 apply extended_full_from_remaining
 intro k hk
 obtain ⟨r,_,hr⟩:=List.any_eq_true.mp (h k hk)
 exact block_receipt r k hr
#print axioms block_receipt
#print axioms full_from_blocks
end RR1296D4B2AuditExtendedBatchMerge

