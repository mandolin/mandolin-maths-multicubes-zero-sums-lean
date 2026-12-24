import D6Tag1DnormMaskReplay
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace D6Tag1DnormActual
open scoped BigOperators
variable {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
/-- Production pair (i,j) accumulates into the column indexed by i^j. -/
def xorSlots (both xor : I→I→I) (δ a b : I→S) (k : I) : S :=
  ∑ i, ∑ j, if xor i j=k then a i*b j*δ (both i j) else 0
theorem xorSlots_read (both xor : I→I→I) (δ τ a b : I→S) :
    (∑ k, xorSlots both xor δ a b k * τ k) =
      ∑ i, ∑ j, a i*b j*(δ (both i j)*τ (xor i j)) := by
  simp only [xorSlots,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  have h : (Finset.univ.filter fun k => xor i j=k) = {xor i j} := by
    ext k
    simp [eq_comm]
  rw [h]
  simp [mul_assoc]
theorem xorSlots_actual_square (both xor : I→I→I) (zeroMask : I) (δ τ err a : I→S) (r : S)
    (hz : err zeroMask=0)
    (he : ∀ i j, δ (both i j)=τ (both i j)^2+r*err (both i j))
    (ht : ∀ i j, τ i*τ j=τ (both i j)^2*τ (xor i j)) :
    (∑ k, xorSlots both xor δ a a k * τ k) =
      (∑ i, a i*τ i)^2+
      r*(∑ i, ∑ j, if both i j=zeroMask then 0 else a i*a j*(err (both i j)*τ (xor i j))) := by
  rw [xorSlots_read,source_dev_square_error r τ δ err a both xor he ht]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : both i j=zeroMask <;> simp [h,hz]
#print axioms xorSlots_read
#print axioms xorSlots_actual_square
end D6Tag1DnormActual


