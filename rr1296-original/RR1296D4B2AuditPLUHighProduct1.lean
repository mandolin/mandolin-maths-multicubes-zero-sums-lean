import RR1296D4B2AuditPLUHighData
namespace RR1296D4B2AuditPLUHighProduct1
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
lemma row7_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨7,by decide⟩) c=tailExp Lf Uf 7 c.val 0 8:=by decide +kernel
#print axioms row7_exact
lemma row8_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨8,by decide⟩) c=tailExp Lf Uf 8 c.val 0 9:=by decide +kernel
#print axioms row8_exact
lemma row9_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨9,by decide⟩) c=tailExp Lf Uf 9 c.val 0 10:=by decide +kernel
#print axioms row9_exact
lemma row10_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨10,by decide⟩) c=tailExp Lf Uf 10 c.val 0 11:=by decide +kernel
#print axioms row10_exact
lemma row11_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨11,by decide⟩) c=tailExp Lf Uf 11 c.val 0 12:=by decide +kernel
#print axioms row11_exact
lemma row12_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨12,by decide⟩) c=tailExp Lf Uf 12 c.val 0 13:=by decide +kernel
#print axioms row12_exact
lemma row13_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨13,by decide⟩) c=tailExp Lf Uf 13 c.val 0 14:=by decide +kernel
#print axioms row13_exact
end RR1296D4B2AuditPLUHighProduct1
