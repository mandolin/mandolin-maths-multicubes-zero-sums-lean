import RR1296D4B2AuditPLUMidPacked
namespace RR1296D4B2AuditPLUMidProduct1
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditPLUMidPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma packed10 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨10,by decide⟩) c))=ipResidue (ipTail Li Ui 10 c.val 0 11):=by decide +kernel
lemma row10_exact (c:Fin n):cachedMatrix midLabel (pF ⟨10,by decide⟩) c=tailExp Lf Uf 10 c.val 0 11:=direct_checked _ 10 c.val 0 11 (packed10 c)
#print axioms row10_exact
lemma packed11 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨11,by decide⟩) c))=ipResidue (ipTail Li Ui 11 c.val 0 12):=by decide +kernel
lemma row11_exact (c:Fin n):cachedMatrix midLabel (pF ⟨11,by decide⟩) c=tailExp Lf Uf 11 c.val 0 12:=direct_checked _ 11 c.val 0 12 (packed11 c)
#print axioms row11_exact
lemma packed12 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨12,by decide⟩) c))=ipResidue (ipTail Li Ui 12 c.val 0 13):=by decide +kernel
lemma row12_exact (c:Fin n):cachedMatrix midLabel (pF ⟨12,by decide⟩) c=tailExp Lf Uf 12 c.val 0 13:=direct_checked _ 12 c.val 0 13 (packed12 c)
#print axioms row12_exact
lemma packed13 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨13,by decide⟩) c))=ipResidue (ipTail Li Ui 13 c.val 0 14):=by decide +kernel
lemma row13_exact (c:Fin n):cachedMatrix midLabel (pF ⟨13,by decide⟩) c=tailExp Lf Uf 13 c.val 0 14:=direct_checked _ 13 c.val 0 14 (packed13 c)
#print axioms row13_exact
lemma packed14 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨14,by decide⟩) c))=ipResidue (ipTail Li Ui 14 c.val 0 15):=by decide +kernel
lemma row14_exact (c:Fin n):cachedMatrix midLabel (pF ⟨14,by decide⟩) c=tailExp Lf Uf 14 c.val 0 15:=direct_checked _ 14 c.val 0 15 (packed14 c)
#print axioms row14_exact
lemma packed15 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨15,by decide⟩) c))=ipResidue (ipTail Li Ui 15 c.val 0 16):=by decide +kernel
lemma row15_exact (c:Fin n):cachedMatrix midLabel (pF ⟨15,by decide⟩) c=tailExp Lf Uf 15 c.val 0 16:=direct_checked _ 15 c.val 0 16 (packed15 c)
#print axioms row15_exact
lemma packed16 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨16,by decide⟩) c))=ipResidue (ipTail Li Ui 16 c.val 0 17):=by decide +kernel
lemma row16_exact (c:Fin n):cachedMatrix midLabel (pF ⟨16,by decide⟩) c=tailExp Lf Uf 16 c.val 0 17:=direct_checked _ 16 c.val 0 17 (packed16 c)
#print axioms row16_exact
lemma packed17 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨17,by decide⟩) c))=ipResidue (ipTail Li Ui 17 c.val 0 18):=by decide +kernel
lemma row17_exact (c:Fin n):cachedMatrix midLabel (pF ⟨17,by decide⟩) c=tailExp Lf Uf 17 c.val 0 18:=direct_checked _ 17 c.val 0 18 (packed17 c)
#print axioms row17_exact
lemma packed18 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨18,by decide⟩) c))=ipResidue (ipTail Li Ui 18 c.val 0 19):=by decide +kernel
lemma row18_exact (c:Fin n):cachedMatrix midLabel (pF ⟨18,by decide⟩) c=tailExp Lf Uf 18 c.val 0 19:=direct_checked _ 18 c.val 0 19 (packed18 c)
#print axioms row18_exact
end RR1296D4B2AuditPLUMidProduct1
