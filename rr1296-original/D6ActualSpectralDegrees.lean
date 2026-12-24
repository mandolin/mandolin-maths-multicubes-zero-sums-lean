import D6ActualExtraMoments
import Mathlib.Algebra.Polynomial.BigOperators
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
theorem linearRev_deg (x : K) : (linearRev x).natDegree≤1 := by
  unfold linearRev
  exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
theorem omitted_deg (r : I→K) (s : Finset I) :
    (∏ j ∈ s,linearRev (r j)).natDegree≤s.card := by
  refine (natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum (fun j _=>linearRev_deg (r j))).trans (by simp)
theorem spectral_omit_deg (r w : I→K) :
    (spectralWeighted (fun i=>linearRev (r i)) (fun i=>C (w i))).natDegree≤Fintype.card I-1 := by
  unfold spectralWeighted omitOne
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ((omitted_deg _ _).trans ?_)
  simp
theorem spectral_omit2_deg (r a b c d : I→K) :
    (spectralWitness (fun i=>linearRev (r i)) (fun i=>C (a i)) (fun i=>C (b i))
      (fun i=>C (c i)) (fun i=>C (d i))).natDegree≤Fintype.card I-2 := by
  unfold spectralWitness omit2
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases e : i=j
  · simp [e]
  · rw [if_neg e,← map_mul,← map_mul,← map_sub]
    refine (natDegree_C_mul_le _ _).trans ((omitted_deg _ _).trans ?_)
    rw [Finset.card_erase_of_mem (by simp [Ne.symm e]),Finset.card_erase_of_mem (by simp)]
    simp only [Finset.card_univ] <;> omega
#print axioms spectral_omit_deg
#print axioms spectral_omit2_deg
end D6ActualJbase


