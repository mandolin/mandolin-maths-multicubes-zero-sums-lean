import RR1296D4B2AuditPLUActualStep
namespace RR1296D4B2AuditPLUTailTruncate
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourAdd RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUActualStep
lemma tailExp_split (L U:Nat→Nat→Four)(r c k a b:Nat):
 tailExp L U r c k (a+b)=fourAdd (tailExp L U r c k a) (tailExp L U r c (k+a) b):=by
 induction a generalizing k with
 |zero=>simp [tailExp,four_zero_add]
 |succ a ih=>
  rw [show a+1+b=(a+b)+1 by omega,tailExp,tailExp,ih (k+1)]
  rw [fourAdd_assoc]
  rw [show k+1+a=k+(a+1) by omega]
lemma tailExp_truncate (L U:Nat→Nat→Four)(f r c:Nat)(hr:r<f)(hL:LowerUnit L f):
 tailExp L U r c 0 f=tailExp L U r c 0 (r+1):=by
 rw [show f=(r+1)+(f-(r+1)) by omega,tailExp_split]
 rw [tailExp_zero_L L U r c (0+(r+1)) (f-(r+1)) (by intro a ha hb;apply hL.2 <;> omega),four_add_zero]
#print axioms tailExp_split
#print axioms tailExp_truncate
end RR1296D4B2AuditPLUTailTruncate

