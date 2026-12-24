import RR1296D4B2AuditPLUMidPacked
namespace RR1296D4B2AuditPLUMidProduct3
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditPLUMidPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma packed28 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨28,by decide⟩) c))=ipResidue (ipTail Li Ui 28 c.val 0 29):=by decide +kernel
lemma row28_exact (c:Fin n):cachedMatrix midLabel (pF ⟨28,by decide⟩) c=tailExp Lf Uf 28 c.val 0 29:=direct_checked _ 28 c.val 0 29 (packed28 c)
#print axioms row28_exact
lemma packed29 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨29,by decide⟩) c))=ipResidue (ipTail Li Ui 29 c.val 0 30):=by decide +kernel
lemma row29_exact (c:Fin n):cachedMatrix midLabel (pF ⟨29,by decide⟩) c=tailExp Lf Uf 29 c.val 0 30:=direct_checked _ 29 c.val 0 30 (packed29 c)
#print axioms row29_exact
lemma packed30 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨30,by decide⟩) c))=ipResidue (ipTail Li Ui 30 c.val 0 31):=by decide +kernel
lemma row30_exact (c:Fin n):cachedMatrix midLabel (pF ⟨30,by decide⟩) c=tailExp Lf Uf 30 c.val 0 31:=direct_checked _ 30 c.val 0 31 (packed30 c)
#print axioms row30_exact
lemma packed31 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨31,by decide⟩) c))=ipResidue (ipTail Li Ui 31 c.val 0 32):=by decide +kernel
lemma row31_exact (c:Fin n):cachedMatrix midLabel (pF ⟨31,by decide⟩) c=tailExp Lf Uf 31 c.val 0 32:=direct_checked _ 31 c.val 0 32 (packed31 c)
#print axioms row31_exact
lemma packed32 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨32,by decide⟩) c))=ipResidue (ipTail Li Ui 32 c.val 0 33):=by decide +kernel
lemma row32_exact (c:Fin n):cachedMatrix midLabel (pF ⟨32,by decide⟩) c=tailExp Lf Uf 32 c.val 0 33:=direct_checked _ 32 c.val 0 33 (packed32 c)
#print axioms row32_exact
lemma packed33 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨33,by decide⟩) c))=ipResidue (ipTail Li Ui 33 c.val 0 34):=by decide +kernel
lemma row33_exact (c:Fin n):cachedMatrix midLabel (pF ⟨33,by decide⟩) c=tailExp Lf Uf 33 c.val 0 34:=direct_checked _ 33 c.val 0 34 (packed33 c)
#print axioms row33_exact
lemma packed34 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨34,by decide⟩) c))=ipResidue (ipTail Li Ui 34 c.val 0 35):=by decide +kernel
lemma row34_exact (c:Fin n):cachedMatrix midLabel (pF ⟨34,by decide⟩) c=tailExp Lf Uf 34 c.val 0 35:=direct_checked _ 34 c.val 0 35 (packed34 c)
#print axioms row34_exact
lemma packed35 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨35,by decide⟩) c))=ipResidue (ipTail Li Ui 35 c.val 0 36):=by decide +kernel
lemma row35_exact (c:Fin n):cachedMatrix midLabel (pF ⟨35,by decide⟩) c=tailExp Lf Uf 35 c.val 0 36:=direct_checked _ 35 c.val 0 36 (packed35 c)
#print axioms row35_exact
lemma packed36 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨36,by decide⟩) c))=ipResidue (ipTail Li Ui 36 c.val 0 37):=by decide +kernel
lemma row36_exact (c:Fin n):cachedMatrix midLabel (pF ⟨36,by decide⟩) c=tailExp Lf Uf 36 c.val 0 37:=direct_checked _ 36 c.val 0 37 (packed36 c)
#print axioms row36_exact
end RR1296D4B2AuditPLUMidProduct3
