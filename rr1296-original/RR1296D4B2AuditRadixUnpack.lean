import RR1296D4B2AuditRadixFour
namespace RR1296D4B2AuditRadixUnpack
open Finset RR1296D4B2AuditRadixDot RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot
def digit (B x i:Nat):Nat:=x/B^i%B
lemma pack_digits (B n x:Nat)(hB:0<B)(hx:x<B^n):
 pack B n (digit B x)=x:=by
 induction n generalizing x with
 |zero=>
  have h:x=0:=by simpa using hx
  simp [pack,h]
 |succ n ih=>
  rw [pack_succ_left]
  have hx':x/B<B^n:=(Nat.div_lt_iff_lt_mul hB).2 (by simpa [pow_succ] using hx)
  have E:(fun i=>digit B x (i+1))=digit B (x/B):=by
   funext i
   unfold digit
   rw [pow_succ',Nat.div_div_eq_div_mul]
  rw [E,ih (x/B) hx']
  simp [digit,Nat.mod_add_div]
lemma pack_rev_digits (B n x:Nat)(hB:0<B)(hx:x<B^n):
 pack B n (fun i=>digit B x (n-1-(n-1-i)))=x:=by
 calc
  _=pack B n (digit B x):=by
   unfold pack
   apply Finset.sum_congr rfl
   intro i hi
   have H:i<n:=by simpa using hi
   change digit B x (n-1-(n-1-i))*B^i=digit B x i*B^i
   rw [show n-1-(n-1-i)=i by omega]
  _=x:=pack_digits B n x hB hx
def leftN (B:Nat)(A:Fin 6→Nat)(k:Nat)(i:Fin 6):Nat:=digit B (A i) k
def rightN (B n:Nat)(C:Fin 6→Nat)(k:Nat)(i:Fin 6):Nat:=digit B (C i) (n-1-k)
theorem nativefree_radix_channels (B n p:Nat)(A C:Fin 6→Nat)(hn:0<n)(hB:0<B)(hb:n*n*p*p<B)
 (hA:∀j,A j<B^n)(hC:∀j,C j<B^n)
 (ha:∀k<n,∀j,leftN B A k j≤p)(hc:∀k<n,∀j,rightN B n C k j≤p):
 radixChannels B n A C=channels (fun i=>natIP (leftN B A i)) (fun i=>natIP (rightN B n C i)) 0 n:=by
 apply radixChannels_eq B n p _ _ hn hb ha hc
 · intro j;exact (pack_digits B n (A j) hB (hA j)).symm
 · intro j;exact (pack_rev_digits B n (C j) hB (hC j)).symm
open RR1296D4B2AuditPLUTail RR1296D4B2AuditFourArithmetic
def pLi (B:Nat)(A:Nat→Fin 6→Nat)(r k:Nat):IPack:=natIP (leftN B (A r) k)
def pUi (B n:Nat)(C:Nat→Fin 6→Nat)(k c:Nat):IPack:=natIP (rightN B n (C c) k)
def pLf (B:Nat)(A:Nat→Fin 6→Nat)(r k:Nat):Four:=decode (pLi B A r k)
def pUf (B n:Nat)(C:Nat→Fin 6→Nat)(k c:Nat):Four:=decode (pUi B n C k c)
theorem packed_only_cell (B n p:Nat)(A C:Nat→Fin 6→Nat)(r c:Nat)(x:Four)
 (hn:0<n)(hB:0<B)(hb:n*n*p*p<B)
 (hA:∀j,A r j<B^n)(hC:∀j,C c j<B^n)
 (ha:∀k<n,∀j,leftN B (A r) k j≤p)(hc:∀k<n,∀j,rightN B n (C c) k j≤p)
 (hcheck:ipResidue (encode x)=ipResidue (radixChannels B n (A r) (C c))):
 x=tailExp (pLf B A) (pUf B n C) r c 0 n:=by
 have E:=nativefree_radix_channels B n p (A r) (C c) hn hB hb hA hC ha hc
 have H:radixChannels B n (A r) (C c)=ipTail (pLi B A) (pUi B n C) r c 0 n:=by
  rw [ipTail_channels]
  exact E
 have K:=checked_ipTail (pLi B A) (pUi B n C) r c 0 n (encode x) (by rw [←H];exact hcheck)
 change x=tailExp (fun r k=>decode (pLi B A r k)) (fun k c=>decode (pUi B n C k c)) r c 0 n
 simpa only [decode_encode] using K
#print axioms packed_only_cell
#print axioms pack_digits
#print axioms pack_rev_digits
#print axioms nativefree_radix_channels
end RR1296D4B2AuditRadixUnpack



