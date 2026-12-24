import RR1296D4B2AuditPLURadixOnlyData
namespace RR1296D4B2AuditPLURadixOnlyOldRow
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixPilot RR1296D4B2AuditPLURadixRow RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditRadixDot RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail RR1296D4B2AuditFourArithmetic
lemma oldLDigit (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP rowN) k j=lN k j:=by
 unfold leftN AP digit
 rw [if_pos rfl,lPack,digit_pack B f _ (by decide) (by intro i hi;exact lt_of_le_of_lt (lBounds i hi j) (by decide)),if_pos hk]
lemma oldL (k:Nat)(hk:k<f):PL rowN k=Lf rowN k:=by
 have E:leftN B (AP rowN) k=lN k:=funext (oldLDigit k hk)
 change RR1296D4B2AuditPLUIntegerDot.decode (natIP (leftN B (AP rowN) k))=Lf rowN k
 rw[E]
 exact decode_Li rowN k
lemma oldU (k:Nat)(hk:k<f)(c:Fin n):PU k c.val=Uf k c.val:=by
 have E:rightN B f (uP c.val) k=uN c.val k:=funext (uPDigit c k hk)
 change RR1296D4B2AuditPLUIntegerDot.decode (natIP (rightN B f (uP c.val) k))=Uf k c.val
 rw[E]
 exact decode_Ui k c.val
lemma tail_change (L U L' U':Nat→Nat→Four)(r c k m:Nat)
 (hL:∀a,k≤a→a<k+m→L r a=L' r a)(hU:∀a,k≤a→a<k+m→U a c=U' a c):
 tailExp L U r c k m=tailExp L' U' r c k m:=by
 induction m generalizing k with
 |zero=>rfl
 |succ m ih=>
  simp only [tailExp]
  rw [hL k (by omega) (by omega),hU k (by omega) (by omega),
    ih (k+1) (by intro a ha hb;apply hL a <;> omega) (by intro a ha hb;apply hU a <;> omega)]
theorem actual_row38 (c:Fin n):cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) c=tailExp PL PU rowN c.val 0 f:=by
 rw [actual_row c]
 apply tail_change
 · intro a ha hb;exact (oldL a (by omega)).symm
 · intro a ha hb;exact (oldU a (by omega) c).symm
#print axioms oldLDigit
#print axioms oldL
#print axioms oldU
#print axioms tail_change
#print axioms actual_row38
end RR1296D4B2AuditPLURadixOnlyOldRow
