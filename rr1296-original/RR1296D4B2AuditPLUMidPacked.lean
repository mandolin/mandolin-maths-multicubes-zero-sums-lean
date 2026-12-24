import RR1296D4B2AuditPLUMidData
import RR1296D4B2AuditPLUIntegerDot
namespace RR1296D4B2AuditPLUMidPacked
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditFourArithmetic RR1296D4B2AuditPLUTail
def packed (a:Array Nat):IPack:=⟨a[0]!,a[1]!,a[2]!,a[3]!,a[4]!,a[5]!⟩
lemma decode_packed (a:Array Nat):RR1296D4B2AuditPLUIntegerDot.decode (packed a)=RR1296D4B2AuditPLUMidData.decode a:=by
 simp [packed,RR1296D4B2AuditPLUIntegerDot.decode,RR1296D4B2AuditPLUMidData.decode]
def Li (r c:Nat):IPack:=packed ((L[r]!)[c]!)
def Ui (r c:Nat):IPack:=packed ((U[r]!)[c]!)
lemma decode_Li (r c:Nat):RR1296D4B2AuditPLUIntegerDot.decode (Li r c)=Lf r c:=decode_packed _
lemma decode_Ui (r c:Nat):RR1296D4B2AuditPLUIntegerDot.decode (Ui r c)=Uf r c:=decode_packed _
lemma direct_checked (a:Four)(r c k n:Nat)
 (h:ipResidue (encode a)=ipResidue (ipTail Li Ui r c k n)):a=tailExp Lf Uf r c k n:=by
 have H:=checked_ipTail Li Ui r c k n (encode a) h
 simpa only [decode_encode,decode_Li,decode_Ui] using H
#print axioms decode_packed
#print axioms direct_checked
end RR1296D4B2AuditPLUMidPacked
