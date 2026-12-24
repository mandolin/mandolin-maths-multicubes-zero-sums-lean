import RR1296D4B2AuditLegacyPlanTransport
import RR1296D4B2AuditUnifiedPackedReceipt
import RR1296D4B2AuditAllLabelReceipt
import RR1296D4B2AuditPLUHighFinal
namespace RR1296D4B2AuditHighestReceiptReuse
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditPLUHighShape RR1296D4B2AuditPLUHighSplit RR1296D4B2AuditPLUHighFinal RR1296D4B2AuditFinitePlanInterface RR1296D4B2AuditLegacyPackedTransport RR1296D4B2AuditLegacyPlanTransport RR1296D4B2AuditUnifiedPackedReceipt RR1296D4B2AuditAllLabelReceipt RR1296D4B2AuditLabelRankBoundary
def d:PackedLabelData highLabel:=⟨legacyA Lf f,legacyC Uf f,pF,oF,Jn,Kn,pc,ic,fun j=>keep[j.val]!⟩
lemma old_plan:FinitePlanChecks hf Lf Uf Jn Kn oF n:=⟨colB,colI,rowB,selectF,nextF,firstF,unitF,belowF,skipF⟩
lemma old_lower:FiniteLowerChecks Lf f:=⟨diagF,lowF⟩
lemma sortedKeep:∀a c:Fin 24,a.val<c.val→keep[a.val]!<keep[c.val]!:=by decide +kernel
theorem actual_receipt:FullChecks highLabel (2^45) 100049 hf hn (fixed_width highLabel) d:=by
 refine ⟨p_left,p_right,legacy_finite_plan hf Lf Uf Jn Kn oF old_plan,legacy_finite_lower Lf old_lower,
  legacy_packed_checks highLabel Lf Uf pF hf all_factor,il,ir,?_,?_,sortedKeep⟩
 · intro k;exact split_left k
 · intro k;exact split_right k
theorem receipt:LabelReceipt highLabel:=Or.inr ⟨hf,d,actual_receipt⟩
#print axioms actual_receipt
#print axioms receipt
end RR1296D4B2AuditHighestReceiptReuse
