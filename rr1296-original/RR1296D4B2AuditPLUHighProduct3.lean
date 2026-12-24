import RR1296D4B2AuditPLUHighData
namespace RR1296D4B2AuditPLUHighProduct3
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
lemma row21_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨21,by decide⟩) c=tailExp Lf Uf 21 c.val 0 22:=by decide +kernel
#print axioms row21_exact
lemma row22_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨22,by decide⟩) c=tailExp Lf Uf 22 c.val 0 23:=by decide +kernel
#print axioms row22_exact
lemma row23_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨23,by decide⟩) c=tailExp Lf Uf 23 c.val 0 24:=by decide +kernel
#print axioms row23_exact
lemma row24_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨24,by decide⟩) c=tailExp Lf Uf 24 c.val 0 25:=by decide +kernel
#print axioms row24_exact
lemma row25_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨25,by decide⟩) c=tailExp Lf Uf 25 c.val 0 26:=by decide +kernel
#print axioms row25_exact
lemma row26_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨26,by decide⟩) c=tailExp Lf Uf 26 c.val 0 27:=by decide +kernel
#print axioms row26_exact
lemma row27_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨27,by decide⟩) c=tailExp Lf Uf 27 c.val 0 28:=by decide +kernel
#print axioms row27_exact
end RR1296D4B2AuditPLUHighProduct3
