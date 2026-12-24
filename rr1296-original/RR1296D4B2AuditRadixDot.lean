import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace RR1296D4B2AuditRadixDot
open Finset
def pack (B n:Nat)(a:Nat→Nat):Nat := ∑ i ∈ range n,a i*B^i
def conv (n:Nat)(a b:Nat→Nat)(k:Nat):Nat :=
 ∑ i ∈ range n,∑ j ∈ range n,if i+j=k then a i*b j else 0
lemma pack_succ_left (B n:Nat)(a:Nat→Nat):
 pack B (n+1) a=a 0+B*pack B n (fun i=>a (i+1)):=by
 unfold pack
 rw [Finset.sum_range_succ']
 simp only [pow_zero,mul_one,Finset.mul_sum]
 rw [add_comm]
 congr 1
 apply Finset.sum_congr rfl
 intro i hi
 rw [pow_succ]
 ring
lemma digit_pack (B n:Nat)(a:Nat→Nat)(hB:0<B)
 (ha:∀ i<n,a i<B)(k:Nat):
 pack B n a / B^k % B=if k<n then a k else 0:=by
 induction n generalizing a k with
 |zero=>simp [pack]
 |succ n ih=>
  rw [pack_succ_left]
  have h0:=ha 0 (by omega)
  cases k with
  |zero=>simp [Nat.mod_eq_of_lt h0]
  |succ k=>
   rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt h0,zero_add,ih (fun i=>a (i+1)) (by intro i hi;apply ha;omega)]
   simp only [Nat.succ_lt_succ_iff,Nat.succ_eq_add_one]
lemma conv_bound (n p:Nat)(a b:Nat→Nat)(ha:∀i<n,a i≤p)(hb:∀j<n,b j≤p)(k:Nat):
 conv n a b k≤n*n*p*p:=by
 unfold conv
 calc
  _≤∑ _i ∈ range n,∑ _j ∈ range n,p*p:=by
   apply Finset.sum_le_sum
   intro i hi
   apply Finset.sum_le_sum
   intro j hj
   split_ifs
   · exact Nat.mul_le_mul (ha i (by simpa using hi)) (hb j (by simpa using hj))
   · omega
  _=n*n*p*p:=by simp <;> ring
lemma pack_mul (B n:Nat)(a b:Nat→Nat):
 pack B n a*pack B n b=pack B (2*n) (conv n a b):=by
 calc
  _=∑ i ∈ range n,∑ j ∈ range n,a i*b j*B^(i+j):=by
   unfold pack
   rw [Finset.sum_mul]
   simp_rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   rw [pow_add];ring
  _=∑ i ∈ range n,∑ j ∈ range n,∑ k ∈ range (2*n),if i+j=k then a i*b j*B^k else 0:=by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   have H:i+j<2*n:=by simp at hi hj;omega
   rw [Finset.sum_eq_single (i+j)]
   · simp
   · intro k hk hkne;simp [hkne.symm]
   · intro h;exact False.elim (h (by simpa using H))
  _=∑ i ∈ range n,∑ k ∈ range (2*n),∑ j ∈ range n,if i+j=k then a i*b j*B^k else 0:=by
   apply Finset.sum_congr rfl
   intro i hi
   rw [Finset.sum_comm]
  _=∑ k ∈ range (2*n),∑ i ∈ range n,∑ j ∈ range n,if i+j=k then a i*b j*B^k else 0:=Finset.sum_comm
  _=pack B (2*n) (conv n a b):=by
   unfold pack conv
   simp_rw [Finset.sum_mul,ite_mul,zero_mul]
lemma center_coeff (n:Nat)(a b:Nat→Nat)(hn:0<n):
 conv n a (fun j=>b (n-1-j)) (n-1)=∑ i ∈ range n,a i*b i:=by
 unfold conv
 apply Finset.sum_congr rfl
 intro i hi
 have H:i<n:=by simpa using hi
 rw [Finset.sum_eq_single (n-1-i)]
 · have E:i+(n-1-i)=n-1:=by omega
   have H2:n-1-(n-1-i)=i:=by omega
   simp [E,H2]
 · intro j hj hne
   have N:i+j≠n-1:=by omega
   simp [N]
 · intro hh
   exact False.elim (hh (by simp;omega))
theorem radix_dot (B n p:Nat)(a b:Nat→Nat)(hn:0<n)(hB:n*n*p*p<B)
 (ha:∀i<n,a i≤p)(hb:∀i<n,b i≤p):
 (pack B n a*pack B n (fun j=>b (n-1-j)))/B^(n-1)%B=∑i ∈ range n,a i*b i:=by
 have hB0:0<B:=lt_of_le_of_lt (Nat.zero_le _) hB
 have hc:∀k<2*n,conv n a (fun j=>b (n-1-j)) k<B:=by
  intro k hk
  exact lt_of_le_of_lt (conv_bound n p a (fun j=>b (n-1-j)) ha (by intro j hj;apply hb;omega) k) hB
 rw [pack_mul,digit_pack B (2*n) _ hB0 hc,if_pos (show n-1<2*n by omega)]
 exact center_coeff n a b hn
def fastPack (B:Nat)(a:Nat→Nat):Nat→Nat→Nat
 | _,0=>0
 | k,n+1=>a k+B*fastPack B a (k+1) n
lemma fastPack_eq (B:Nat)(a:Nat→Nat)(k n:Nat):
 fastPack B a k n=pack B n (fun i=>a (k+i)):=by
 induction n generalizing k with
 |zero=>simp [fastPack,pack]
 |succ n ih=>
  rw [fastPack,ih,pack_succ_left]
  simp only [Nat.add_zero]
  have E:(fun i=>a (k+1+i))=(fun i=>a (k+(i+1))):=by
   funext i
   rw [show k+1+i=k+(i+1) by omega]
  rw [E]
#print axioms fastPack_eq
#print axioms digit_pack
#print axioms pack_mul
#print axioms center_coeff
#print axioms radix_dot
end RR1296D4B2AuditRadixDot






