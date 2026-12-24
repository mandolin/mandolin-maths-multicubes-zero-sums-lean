import RR1296D4B2AuditPLUMidPacked
namespace RR1296D4B2AuditPLUMidProduct0
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditPLUMidPacked
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma packed1 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨1,by decide⟩) c))=ipResidue (ipTail Li Ui 1 c.val 0 2):=by decide +kernel
lemma row1_exact (c:Fin n):cachedMatrix midLabel (pF ⟨1,by decide⟩) c=tailExp Lf Uf 1 c.val 0 2:=direct_checked _ 1 c.val 0 2 (packed1 c)
#print axioms row1_exact
lemma packed2 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨2,by decide⟩) c))=ipResidue (ipTail Li Ui 2 c.val 0 3):=by decide +kernel
lemma row2_exact (c:Fin n):cachedMatrix midLabel (pF ⟨2,by decide⟩) c=tailExp Lf Uf 2 c.val 0 3:=direct_checked _ 2 c.val 0 3 (packed2 c)
#print axioms row2_exact
lemma packed3 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨3,by decide⟩) c))=ipResidue (ipTail Li Ui 3 c.val 0 4):=by decide +kernel
lemma row3_exact (c:Fin n):cachedMatrix midLabel (pF ⟨3,by decide⟩) c=tailExp Lf Uf 3 c.val 0 4:=direct_checked _ 3 c.val 0 4 (packed3 c)
#print axioms row3_exact
lemma packed4 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨4,by decide⟩) c))=ipResidue (ipTail Li Ui 4 c.val 0 5):=by decide +kernel
lemma row4_exact (c:Fin n):cachedMatrix midLabel (pF ⟨4,by decide⟩) c=tailExp Lf Uf 4 c.val 0 5:=direct_checked _ 4 c.val 0 5 (packed4 c)
#print axioms row4_exact
lemma packed5 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨5,by decide⟩) c))=ipResidue (ipTail Li Ui 5 c.val 0 6):=by decide +kernel
lemma row5_exact (c:Fin n):cachedMatrix midLabel (pF ⟨5,by decide⟩) c=tailExp Lf Uf 5 c.val 0 6:=direct_checked _ 5 c.val 0 6 (packed5 c)
#print axioms row5_exact
lemma packed6 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨6,by decide⟩) c))=ipResidue (ipTail Li Ui 6 c.val 0 7):=by decide +kernel
lemma row6_exact (c:Fin n):cachedMatrix midLabel (pF ⟨6,by decide⟩) c=tailExp Lf Uf 6 c.val 0 7:=direct_checked _ 6 c.val 0 7 (packed6 c)
#print axioms row6_exact
lemma packed7 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨7,by decide⟩) c))=ipResidue (ipTail Li Ui 7 c.val 0 8):=by decide +kernel
lemma row7_exact (c:Fin n):cachedMatrix midLabel (pF ⟨7,by decide⟩) c=tailExp Lf Uf 7 c.val 0 8:=direct_checked _ 7 c.val 0 8 (packed7 c)
#print axioms row7_exact
lemma packed8 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨8,by decide⟩) c))=ipResidue (ipTail Li Ui 8 c.val 0 9):=by decide +kernel
lemma row8_exact (c:Fin n):cachedMatrix midLabel (pF ⟨8,by decide⟩) c=tailExp Lf Uf 8 c.val 0 9:=direct_checked _ 8 c.val 0 9 (packed8 c)
#print axioms row8_exact
lemma packed9 : ∀ c:Fin n,ipResidue (encode (cachedMatrix midLabel (pF ⟨9,by decide⟩) c))=ipResidue (ipTail Li Ui 9 c.val 0 10):=by decide +kernel
lemma row9_exact (c:Fin n):cachedMatrix midLabel (pF ⟨9,by decide⟩) c=tailExp Lf Uf 9 c.val 0 10:=direct_checked _ 9 c.val 0 10 (packed9 c)
#print axioms row9_exact
end RR1296D4B2AuditPLUMidProduct0
