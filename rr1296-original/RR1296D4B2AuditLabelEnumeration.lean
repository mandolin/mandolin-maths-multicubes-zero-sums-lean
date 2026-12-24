import RR1296D4B2AuditAllLabelReceipt
namespace RR1296D4B2AuditLabelEnumeration
open Multicubes RR1296D4B2AuditAllLabelReceipt
def labelAt (m:Fin 16)(t:Fin 81):RRLabel:=
 (fun j=>⟨m.val/2^j.val%2,by omega⟩,fun j=>⟨t.val/3^j.val%3,by omega⟩)
def binaryCode (a:Fin 4→Fin 2):Nat:=(a 0).val+2*(a 1).val+4*(a 2).val+8*(a 3).val
def tritCode (a:Fin 4→Fin 3):Nat:=(a 0).val+3*(a 1).val+9*(a 2).val+27*(a 3).val
lemma binaryCode_bound (a:Fin 4→Fin 2):binaryCode a<16:=by
 have h0:=(a 0).isLt;have h1:=(a 1).isLt;have h2:=(a 2).isLt;have h3:=(a 3).isLt
 unfold binaryCode;omega
lemma tritCode_bound (a:Fin 4→Fin 3):tritCode a<81:=by
 have h0:=(a 0).isLt;have h1:=(a 1).isLt;have h2:=(a 2).isLt;have h3:=(a 3).isLt
 unfold tritCode;omega
def labelIndex (b:RRLabel):Fin 16×Fin 81:=
 (⟨binaryCode b.1,binaryCode_bound b.1⟩,⟨tritCode b.2,tritCode_bound b.2⟩)
lemma labelAt_index (b:RRLabel):labelAt (labelIndex b).1 (labelIndex b).2=b:=by
 apply Prod.ext
 · funext j
   have h0:=(b.1 0).isLt;have h1:=(b.1 1).isLt;have h2:=(b.1 2).isLt;have h3:=(b.1 3).isLt
   fin_cases j <;> apply Fin.ext <;> simp [labelAt,labelIndex,binaryCode] <;> omega
 · funext j
   have h0:=(b.2 0).isLt;have h1:=(b.2 1).isLt;have h2:=(b.2 2).isLt;have h3:=(b.2 3).isLt
   fin_cases j <;> apply Fin.ext <;> simp [labelAt,labelIndex,tritCode] <;> omega
theorem all_receipts_of_indexed (h:∀m:Fin 16,∀t:Fin 81,LabelReceipt (labelAt m t)):∀b:RRLabel,LabelReceipt b:=by
 intro b
 have H:=h (labelIndex b).1 (labelIndex b).2
 rwa [labelAt_index] at H
#print axioms labelAt_index
#print axioms all_receipts_of_indexed
end RR1296D4B2AuditLabelEnumeration

