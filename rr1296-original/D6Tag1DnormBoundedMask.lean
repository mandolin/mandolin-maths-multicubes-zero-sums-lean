import D6Tag1DnormMaskReplay
import Mathlib.Tactic.LinearCombination
namespace D6Tag1DnormActual
def andMask (k : Nat) (i j : Fin (2^k)) : Fin (2^k) :=
  ⟨i.val &&& j.val,Nat.and_lt_two_pow _ j.isLt⟩
def xorMask (k : Nat) (i j : Fin (2^k)) : Fin (2^k) :=
  ⟨i.val ^^^ j.val,Nat.xor_lt_two_pow i.isLt j.isLt⟩
theorem prefix_tau_mul {S : Type*} [CommRing S] (t : Nat→S) (i j k : Nat) :
    maskPrefix t k i * maskPrefix t k j =
    (maskPrefix t k (i &&& j))^2*maskPrefix t k (i ^^^ j) := by
  induction k with
  | zero => simp [maskPrefix]
  | succ k ih =>
    simp only [prefix_next,Nat.testBit_and,Nat.testBit_xor]
    cases hi : i.testBit k <;> cases hj : j.testBit k <;> simp [hi,hj,Bool.xor]
    · exact ih
    · linear_combination t k * ih
    · linear_combination t k * ih
    · linear_combination (t k)^2 * ih
theorem field_taumu {S : Type*} [CommRing S] (t : Nat→S) (k : Nat) (i j : Fin (2^k)) :
    maskPrefix t k i.val * maskPrefix t k j.val =
    (maskPrefix t k (andMask k i j).val)^2*maskPrefix t k (xorMask k i j).val :=
  prefix_tau_mul t i.val j.val k
#print axioms field_taumu
end D6Tag1DnormActual

