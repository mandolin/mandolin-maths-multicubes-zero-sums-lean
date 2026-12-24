import RR1296D4B2AuditFourAdd
import RR1296D4B2AuditFourUnits
namespace RR1296D4B2AuditPLUTail
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourAdd RR1296D4B2AuditFourUnits
def tailExp (L U:Nat→Nat→Four)(r c:Nat):Nat→Nat→Four
 | k, 0 => zeroF
 | k, n+1 => fourAdd (fourMul (L r k) (U k c)) (tailExp L U r c (k+1) n)
lemma tailExp_zero_L (L U:Nat→Nat→Four)(r c k n:Nat)
 (h:∀a, k≤a→a<k+n→L r a=zeroF):tailExp L U r c k n=zeroF:=by
 induction n generalizing k with
 |zero=>rfl
 |succ n ih=>
  rw [tailExp,h k (by omega) (by omega),four_zero_mul,ih (k+1) (by intro a ha hb;apply h a <;> omega),four_zero_add]
lemma tailExp_zero_U (L U:Nat→Nat→Four)(r c k n:Nat)
 (h:∀a, k≤a→a<k+n→U a c=zeroF):tailExp L U r c k n=zeroF:=by
 induction n generalizing k with
 |zero=>rfl
 |succ n ih=>
  rw [tailExp,h k (by omega) (by omega),four_mul_zero,ih (k+1) (by intro a ha hb;apply h a <;> omega),four_zero_add]
lemma tailExp_selected_row (L U:Nat→Nat→Four)(k c n:Nat)(hdiag:L k k=oneF)
 (h:∀a,k<a→a<k+n+1→L k a=zeroF):
 tailExp L U k c k (n+1)=U k c:=by
 rw [tailExp,hdiag,four_one_mul,tailExp_zero_L L U k c (k+1) n (by intro a ha hb;apply h a <;> omega),four_add_zero]
lemma tailExp_pivot_col (L U:Nat→Nat→Four)(r k j n:Nat)
 (h:∀a,k<a→a<k+n+1→U a j=zeroF):
 tailExp L U r j k (n+1)=fourMul (L r k) (U k j):=by
 rw [tailExp,tailExp_zero_U L U r j (k+1) n (by intro a ha hb;apply h a <;> omega),four_add_zero]
lemma tailExp_canonical_zero (L U:Nat→Nat→Four)(r c k n:Nat)
 (h:∀a,k≤a→a<k+n→(U a c).plus=0):(tailExp L U r c k n).plus=0:=by
 induction n generalizing k with
 |zero=>rfl
 |succ n ih=>
  change (L r k).plus*(U k c).plus+(tailExp L U r c (k+1) n).plus=0
  rw [h k (by omega) (by omega),mul_zero,zero_add,ih (k+1) (by intro a ha hb;apply h a <;> omega)]
local instance : Std.Associative fourMul:=⟨four_assoc⟩
local instance : Std.Commutative fourMul:=⟨four_comm⟩
lemma lower_tail_cancel (ell piv inv p rest:Four)(h:fourMul piv inv=oneF):
 fourSub (fourAdd (fourMul ell p) rest) (fourMul (fourMul ell piv) (fourMul p inv))=rest:=by
 have E:fourMul (fourMul ell piv) (fourMul p inv)=fourMul ell p:=by
  calc
   _=fourMul (fourMul ell p) (fourMul piv inv):=by ac_rfl
   _=_:=by rw [h,four_one]
 rw [E,four_sub_add_cancel]
#print axioms tailExp_selected_row
#print axioms tailExp_pivot_col
#print axioms tailExp_canonical_zero
#print axioms lower_tail_cancel
end RR1296D4B2AuditPLUTail

