import RR1296D4B2AuditPLUHighData
namespace RR1296D4B2AuditPLUHighProduct2
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
lemma row14_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨14,by decide⟩) c=tailExp Lf Uf 14 c.val 0 15:=by decide +kernel
#print axioms row14_exact
lemma row15_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨15,by decide⟩) c=tailExp Lf Uf 15 c.val 0 16:=by decide +kernel
#print axioms row15_exact
lemma row16_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨16,by decide⟩) c=tailExp Lf Uf 16 c.val 0 17:=by decide +kernel
#print axioms row16_exact
lemma row17_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨17,by decide⟩) c=tailExp Lf Uf 17 c.val 0 18:=by decide +kernel
#print axioms row17_exact
lemma row18_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨18,by decide⟩) c=tailExp Lf Uf 18 c.val 0 19:=by decide +kernel
#print axioms row18_exact
lemma row19_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨19,by decide⟩) c=tailExp Lf Uf 19 c.val 0 20:=by decide +kernel
#print axioms row19_exact
lemma row20_exact : ∀ c:Fin n,cachedMatrix highLabel (pF ⟨20,by decide⟩) c=tailExp Lf Uf 20 c.val 0 21:=by decide +kernel
#print axioms row20_exact
end RR1296D4B2AuditPLUHighProduct2
