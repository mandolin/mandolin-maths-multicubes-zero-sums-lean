import RR1296D4B2AuditPLUMidPacked
namespace RR1296D4B2AuditPLUMidDirectPilot
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditPLUMidPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma packed37 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨37,by decide⟩) c))=ipResidue (ipTail Li Ui 37 c.val 0 38):=by decide +kernel
lemma row37_exact (c:Fin n):cachedMatrix midLabel (pF ⟨37,by decide⟩) c=tailExp Lf Uf 37 c.val 0 38:=direct_checked _ 37 c.val 0 38 (packed37 c)
#print axioms packed37
#print axioms row37_exact
end RR1296D4B2AuditPLUMidDirectPilot
