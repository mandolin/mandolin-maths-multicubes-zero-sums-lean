import RR1296D4B2AuditPLUHighData
namespace RR1296D4B2AuditPLUHighProduct0
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
lemma row1_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨1,by decide⟩) c=tailExp Lf Uf 1 c.val 0 2:=by decide +kernel
#print axioms row1_exact
lemma row2_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨2,by decide⟩) c=tailExp Lf Uf 2 c.val 0 3:=by decide +kernel
#print axioms row2_exact
lemma row3_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨3,by decide⟩) c=tailExp Lf Uf 3 c.val 0 4:=by decide +kernel
#print axioms row3_exact
lemma row4_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨4,by decide⟩) c=tailExp Lf Uf 4 c.val 0 5:=by decide +kernel
#print axioms row4_exact
lemma row5_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨5,by decide⟩) c=tailExp Lf Uf 5 c.val 0 6:=by decide +kernel
#print axioms row5_exact
lemma row6_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨6,by decide⟩) c=tailExp Lf Uf 6 c.val 0 7:=by decide +kernel
#print axioms row6_exact
end RR1296D4B2AuditPLUHighProduct0
