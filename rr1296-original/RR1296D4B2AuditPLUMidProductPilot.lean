import RR1296D4B2AuditPLUMidData
import RR1296D4B2AuditPLUIntegerDot
namespace RR1296D4B2AuditPLUMidProductPilot
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUIntegerDot
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma packed0 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨0,by decide⟩) c))=ipResidue (ipTail (fun a b=>encode (Lf a b)) (fun a b=>encode (Uf a b)) 0 c.val 0 1):=by decide +kernel
lemma row0_exact (c:Fin n):cachedMatrix midLabel (pF ⟨0,by decide⟩) c=tailExp Lf Uf 0 c.val 0 1:=checked_four_tail Lf Uf 0 c.val 0 1 _ (packed0 c)
#print axioms packed0
#print axioms row0_exact
lemma packed38 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨38,by decide⟩) c))=ipResidue (ipTail (fun a b=>encode (Lf a b)) (fun a b=>encode (Uf a b)) 38 c.val 0 39):=by decide +kernel
lemma row38_exact (c:Fin n):cachedMatrix midLabel (pF ⟨38,by decide⟩) c=tailExp Lf Uf 38 c.val 0 39:=checked_four_tail Lf Uf 38 c.val 0 39 _ (packed38 c)
#print axioms packed38
#print axioms row38_exact
end RR1296D4B2AuditPLUMidProductPilot
