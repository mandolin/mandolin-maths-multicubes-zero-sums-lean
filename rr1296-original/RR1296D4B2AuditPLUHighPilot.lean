import RR1296D4B2AuditPLUHighData
namespace RR1296D4B2AuditPLUHighPilot
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
lemma row0_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨0,hf⟩) c=tailExp Lf Uf 0 c.val 0 1:=by decide +kernel
#print axioms row0_exact
end RR1296D4B2AuditPLUHighPilot
