import D6Tag1DnormSourceLayer
import Mathlib.Algebra.BigOperators.Fin
namespace D6Tag1DnormActual
open scoped BigOperators
variable {S : Type*} [CommRing S]
def splitEq (k : Nat) : 2^(k+1)=2^k+2^k := by rw [pow_succ]; exact Nat.mul_two _
def lower (k : Nat) (V : Fin (2^(k+1))→S) (i : Fin (2^k)) : S :=
  V (Fin.cast (splitEq k).symm (Fin.castAdd (2^k) i))
def upper (k : Nat) (V : Fin (2^(k+1))→S) (i : Fin (2^k)) : S :=
  V (Fin.cast (splitEq k).symm (Fin.natAdd (2^k) i))
theorem prefix_same (t : Nat→S) (a b d : Nat)
    (h : ∀ j < d, a.testBit j=b.testBit j) :
    maskPrefix t d a=maskPrefix t d b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [prefix_next,prefix_next,h d (Nat.lt_succ_self d)]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self d)))]
theorem prefix_low (t : Nat→S) (k : Nat) (i : Fin (2^k)) :
    maskPrefix t (k+1) i.val=maskPrefix t k i.val := by
  rw [prefix_next,Nat.testBit_lt_two_pow i.isLt]
  rfl
theorem prefix_high (t : Nat→S) (k : Nat) (i : Fin (2^k)) :
    maskPrefix t (k+1) (2^k+i.val)=maskPrefix t k i.val*t k := by
  rw [prefix_next,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow i.isLt]
  simp only [Bool.not_false, if_true]
  rw [prefix_same t (2^k+i.val) i.val k (fun j hj => Nat.testBit_two_pow_add_gt hj _)]
theorem dev_split_source (t : Nat→S) (k : Nat) (V : Fin (2^(k+1))→S) :
    devAt t (k+1) V=devAt t k (lower k V)+devAt t k (upper k V)*t k := by
  unfold devAt
  calc
    _ = ∑ i : Fin (2^k+2^k), V (Fin.cast (splitEq k).symm i)*maskPrefix t (k+1) i.val := by
      apply Fintype.sum_equiv (finCongr (splitEq k))
      intro i
      simp
    _ = _ := by
      rw [Fin.sum_univ_add,Finset.sum_mul]
      simp only [lower,upper,Fin.val_castAdd,Fin.val_natAdd,prefix_low,prefix_high,mul_assoc]
#print axioms dev_split_source
end D6Tag1DnormActual
