import RR1296D4B2AuditLabelEnumeration
namespace RR1296D4B2AuditLinearBatch
open Multicubes RR1296D4B2AuditLabelEnumeration RR1296D4B2AuditAllLabelReceipt
def labelLinear (k:Fin 1296):RRLabel:=
 labelAt ⟨k.val/81,by have h:=k.isLt;omega⟩ ⟨k.val%81,by omega⟩
lemma labelLinear_pair (m:Fin 16)(t:Fin 81):
 labelLinear ⟨m.val*81+t.val,by have hm:=m.isLt;have ht:=t.isLt;omega⟩=labelAt m t:=by
 unfold labelLinear
 congr 1
 · apply Fin.ext
   change (m.val*81+t.val)/81=m.val
   have hm:=m.isLt;have ht:=t.isLt
   omega
 · apply Fin.ext
   change (m.val*81+t.val)%81=t.val
   have hm:=m.isLt;have ht:=t.isLt
   omega
theorem all_receipts_of_linear (h:∀k:Fin 1296,LabelReceipt (labelLinear k)):∀b:RRLabel,LabelReceipt b:=by
 apply all_receipts_of_indexed
 intro m t
 have H:=h ⟨m.val*81+t.val,by have hm:=m.isLt;have ht:=t.isLt;omega⟩
 rwa [labelLinear_pair] at H
def batchIndex (start len:Nat)(h:start+len≤1296)(k:Fin len):Fin 1296:=
 ⟨start+k.val,by have hk:=k.isLt;omega⟩
#print axioms labelLinear_pair
#print axioms all_receipts_of_linear
end RR1296D4B2AuditLinearBatch

