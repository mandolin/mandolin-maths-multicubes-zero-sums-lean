import RR1296D4B2AuditHighestReceiptReuse
import RR1296D4B2AuditMidReceiptReuse
import RR1296D4B2AuditRadixReceiptReuse
import RR1296D4B2AuditLinearBatch
import RR1296D4B2ReceiptBatch688To690
namespace RR1296D4B2AuditSixKnownReceipts
open Multicubes RR1296D4B2AuditAllLabelReceipt RR1296D4B2AuditLinearBatch
def knownIds:List Nat:=[0,688,689,1292,1294,1295]
lemma zero_receipt:LabelReceipt (labelLinear 0):=Or.inl (by decide +kernel)
lemma high_eq:labelLinear 1295=RR1296D4B2AuditPLUHighData.highLabel:=by
 apply Prod.ext <;> funext j <;> fin_cases j <;> decide
lemma mid_eq:labelLinear 1294=RR1296D4B2AuditPLUMidData.midLabel:=by
 apply Prod.ext <;> funext j <;> fin_cases j <;> decide
lemma radix_eq:labelLinear 1292=RR1296D4B2AuditPLURadixData.radixLabel:=by
 apply Prod.ext <;> funext j <;> fin_cases j <;> decide
lemma radix_receipt:LabelReceipt RR1296D4B2AuditPLURadixData.radixLabel:=
 Or.inr ⟨RR1296D4B2AuditPLURadixData.hf,RR1296D4B2AuditRadixReceiptReuse.d,RR1296D4B2AuditRadixReceiptReuse.actual_receipt⟩
theorem known_receipts (k:Fin 1296)(hk:k.val∈knownIds):LabelReceipt (labelLinear k):=by
 simp [knownIds] at hk
 rcases hk with h|h|h|h|h|h
 · have E:k=0:=h
   rw [E];exact zero_receipt
 · have E:k=688:=Fin.ext h
   rw [E];exact RR1296D4B2ReceiptBatch688To690.L688.receipt
 · have E:k=689:=Fin.ext h
   rw [E];exact RR1296D4B2ReceiptBatch688To690.L689.receipt
 · have E:k=1292:=Fin.ext h
   rw [E,radix_eq];exact radix_receipt
 · have E:k=1294:=Fin.ext h
   rw [E,mid_eq];exact RR1296D4B2AuditMidReceiptReuse.receipt
 · have E:k=1295:=Fin.ext h
   rw [E,high_eq];exact RR1296D4B2AuditHighestReceiptReuse.receipt
theorem full_from_remaining (h:∀k:Fin 1296,k.val∉knownIds→LabelReceipt (labelLinear k)):∀b:RRLabel,LabelReceipt b:=by
 apply all_receipts_of_linear
 intro k
 by_cases hk:k.val∈knownIds
 · exact known_receipts k hk
 · exact h k hk
#print axioms known_receipts
#print axioms full_from_remaining
end RR1296D4B2AuditSixKnownReceipts

