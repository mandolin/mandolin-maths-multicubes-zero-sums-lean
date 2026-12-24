import RR1296D4B2AuditPLUMidPacked
namespace RR1296D4B2AuditPLUMidProduct2
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditPLUMidPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma packed19 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨19,by decide⟩) c))=ipResidue (ipTail Li Ui 19 c.val 0 20):=by decide +kernel
lemma row19_exact (c:Fin n):cachedMatrix midLabel (pF ⟨19,by decide⟩) c=tailExp Lf Uf 19 c.val 0 20:=direct_checked _ 19 c.val 0 20 (packed19 c)
#print axioms row19_exact
lemma packed20 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨20,by decide⟩) c))=ipResidue (ipTail Li Ui 20 c.val 0 21):=by decide +kernel
lemma row20_exact (c:Fin n):cachedMatrix midLabel (pF ⟨20,by decide⟩) c=tailExp Lf Uf 20 c.val 0 21:=direct_checked _ 20 c.val 0 21 (packed20 c)
#print axioms row20_exact
lemma packed21 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨21,by decide⟩) c))=ipResidue (ipTail Li Ui 21 c.val 0 22):=by decide +kernel
lemma row21_exact (c:Fin n):cachedMatrix midLabel (pF ⟨21,by decide⟩) c=tailExp Lf Uf 21 c.val 0 22:=direct_checked _ 21 c.val 0 22 (packed21 c)
#print axioms row21_exact
lemma packed22 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨22,by decide⟩) c))=ipResidue (ipTail Li Ui 22 c.val 0 23):=by decide +kernel
lemma row22_exact (c:Fin n):cachedMatrix midLabel (pF ⟨22,by decide⟩) c=tailExp Lf Uf 22 c.val 0 23:=direct_checked _ 22 c.val 0 23 (packed22 c)
#print axioms row22_exact
lemma packed23 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨23,by decide⟩) c))=ipResidue (ipTail Li Ui 23 c.val 0 24):=by decide +kernel
lemma row23_exact (c:Fin n):cachedMatrix midLabel (pF ⟨23,by decide⟩) c=tailExp Lf Uf 23 c.val 0 24:=direct_checked _ 23 c.val 0 24 (packed23 c)
#print axioms row23_exact
lemma packed24 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨24,by decide⟩) c))=ipResidue (ipTail Li Ui 24 c.val 0 25):=by decide +kernel
lemma row24_exact (c:Fin n):cachedMatrix midLabel (pF ⟨24,by decide⟩) c=tailExp Lf Uf 24 c.val 0 25:=direct_checked _ 24 c.val 0 25 (packed24 c)
#print axioms row24_exact
lemma packed25 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨25,by decide⟩) c))=ipResidue (ipTail Li Ui 25 c.val 0 26):=by decide +kernel
lemma row25_exact (c:Fin n):cachedMatrix midLabel (pF ⟨25,by decide⟩) c=tailExp Lf Uf 25 c.val 0 26:=direct_checked _ 25 c.val 0 26 (packed25 c)
#print axioms row25_exact
lemma packed26 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨26,by decide⟩) c))=ipResidue (ipTail Li Ui 26 c.val 0 27):=by decide +kernel
lemma row26_exact (c:Fin n):cachedMatrix midLabel (pF ⟨26,by decide⟩) c=tailExp Lf Uf 26 c.val 0 27:=direct_checked _ 26 c.val 0 27 (packed26 c)
#print axioms row26_exact
lemma packed27 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨27,by decide⟩) c))=ipResidue (ipTail Li Ui 27 c.val 0 28):=by decide +kernel
lemma row27_exact (c:Fin n):cachedMatrix midLabel (pF ⟨27,by decide⟩) c=tailExp Lf Uf 27 c.val 0 28:=direct_checked _ 27 c.val 0 28 (packed27 c)
#print axioms row27_exact
end RR1296D4B2AuditPLUMidProduct2
