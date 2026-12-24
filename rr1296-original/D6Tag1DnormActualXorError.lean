import D6Tag1DnormActualStep
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace D6Tag1DnormActual
open scoped BigOperators
variable {S : Type*} [CommRing S]
/-- The actual error extension over one input bit. -/
def extendErr (e δ τold n : S) := e*δ+τold^2*n
theorem extendErr_exact (r e dop δ τold τnew n : S)
    (he : dop=τold^2+r*e) (hδ : δ=τnew^2+r*n) :
    dop*δ=(τold*τnew)^2+r*extendErr e δ τold n := by
  rw [he]
  unfold extendErr
  rw [hδ]
  ring
theorem xor_pair_error (r e dmn tmn tx ti tj : S)
    (he : dmn=tmn^2+r*e) (ht : ti*tj=tmn^2*tx) :
    dmn*tx=ti*tj+r*(e*tx) := by rw [he,ht]; ring
theorem source_dev_square_error {I : Type*} [Fintype I]
    (r : S) (τ δ err a : I→S) (both xor : I→I→I)
    (he : ∀ i j, δ (both i j)=τ (both i j)^2+r*err (both i j))
    (ht : ∀ i j, τ i*τ j=τ (both i j)^2*τ (xor i j)) :
    (∑ i, ∑ j, a i*a j*(δ (both i j)*τ (xor i j))) =
      (∑ i, a i*τ i)^2+
      r*(∑ i, ∑ j, a i*a j*(err (both i j)*τ (xor i j))) := by
  rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [xor_pair_error r _ _ _ _ _ _ (he i j) (ht i j)]
  ring
#print axioms extendErr_exact
#print axioms source_dev_square_error
end D6Tag1DnormActual
