import RR1296D4B2AuditPLURadixRow
import RR1296D4B2AuditRadixUnpack
namespace RR1296D4B2AuditPLURadixCachedU
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixPilot RR1296D4B2AuditPLURadixRow RR1296D4B2AuditRadixDot RR1296D4B2AuditRadixFour RR1296D4B2AuditRadixUnpack RR1296D4B2AuditPLUIntegerDot
lemma pack_lt (base n:Nat)(a:Nat→Nat)(ha:∀i<n,a i<base):pack base n a<base^n:=by
 induction n generalizing a with
 |zero=>simp [pack]
 |succ n ih=>
  rw [pack_succ_left,pow_succ']
  have h0:=ha 0 (by omega)
  have H:=ih (fun i=>a (i+1)) (by intro i hi;apply ha;omega)
  calc
   _<base+base*pack base n (fun i=>a (i+1)):=Nat.add_lt_add_right h0 _
   _=base*(pack base n (fun i=>a (i+1))+1):=by ring
   _≤base*base^n:=Nat.mul_le_mul_left _ (Nat.succ_le_of_lt H)
lemma uPackExact (c:Fin n)(j:Fin 6):uP c.val j=pack B f (fun k=>uN c.val (f-1-k) j):=by
 by_cases h:c.val<62
 · exact uPack62 ⟨c.val,h⟩ j
 · have e:c=⟨colN,cBound⟩:=by apply Fin.ext;have H:=n_val;have h1:=c.isLt;change c.val=n-1;omega
   rw[e];exact uPack j
lemma uBoundsExact (c:Fin n)(k:Nat)(hk:k<f)(j:Fin 6):uN c.val k j≤100049:=by
 by_cases h:c.val<62
 · exact uBounds62 ⟨c.val,h⟩ k hk j
 · have e:c=⟨colN,cBound⟩:=by apply Fin.ext;have H:=n_val;have h1:=c.isLt;change c.val=n-1;omega
   rw[e];exact uBounds k hk j
lemma uPLimit (c:Fin n)(j:Fin 6):uP c.val j<B^f:=by
 rw [uPackExact]
 apply pack_lt
 intro k hk
 exact lt_of_le_of_lt (uBoundsExact c (f-1-k) (by omega) j) (by decide)
lemma uPDigit (c:Fin n)(k:Nat)(hk:k<f)(j:Fin 6):rightN B f (uP c.val) k j=uN c.val k j:=by
 unfold rightN digit
 rw[uPackExact,digit_pack B f _ (by decide) (by intro i hi;exact lt_of_le_of_lt (uBoundsExact c (f-1-i) (by omega) j) (by decide)),if_pos (show f-1-k<f by omega)]
 change uN c.val (f-1-(f-1-k)) j=uN c.val k j
 rw [show f-1-(f-1-k)=k by omega]
lemma uPDigitBound (c:Fin n)(k:Nat)(hk:k<f)(j:Fin 6):rightN B f (uP c.val) k j≤100049:=by
 rw[uPDigit c k hk j];exact uBoundsExact c k hk j
#print axioms pack_lt
#print axioms uPLimit
#print axioms uPDigit
#print axioms uPDigitBound
end RR1296D4B2AuditPLURadixCachedU
