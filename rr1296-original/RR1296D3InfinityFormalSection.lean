import RR1296D3ActualBoundedNormalForm
namespace RR1296D3InfinityFormalSection
open Polynomial RR1296D3InfinityLeadingNonCancellation RR1296D3ActualBoundedNormalForm
open scoped BigOperators
variable {K : Type*} [Field K]
noncomputable def normalizedAt (m : Nat) (p : Fin 3 → Polynomial K)
    (W : PowerSeries K) : PowerSeries K :=
  ∑ j : Fin 3, ∑ a : Fin (m-2*j.val+1),
    PowerSeries.C ((p j).coeff a.val) *
      PowerSeries.X^(m-2*j.val-a.val) * W^j.val
theorem normalizedAt_const (m : Nat) (p : Fin 3 → Polynomial K) (W : PowerSeries K) :
    PowerSeries.constantCoeff (normalizedAt m p W) =
      ∑ j : Fin 3, (p j).coeff (m-2*j.val) * (PowerSeries.constantCoeff W)^j.val := by
  classical
  unfold normalizedAt
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  let last : Fin (m-2*j.val+1) := ⟨m-2*j.val, by omega⟩
  rw [Finset.sum_eq_single last]
  · simp [last]
  · intro a _ ha
    have hne : a.val ≠ m-2*j.val := fun h => ha (Fin.ext h)
    have hpos : m-2*j.val-a.val ≠ 0 := by have hh := a.isLt; omega
    simp [hpos]
  · simp
theorem actualInfinity_leading (m : Nat) (p : Fin 3 → Polynomial K) (W : PowerSeries K) :
    PowerSeries.constantCoeff (normalizedAt m p W) =
      (leadingPolynomial (fun j : Fin 3 => (p j).coeff (m-2*j.val))).eval (PowerSeries.constantCoeff W) := by
  rw [normalizedAt_const]
  simp [Fin.sum_univ_three,leadingPolynomial]
#print axioms normalizedAt_const
#print axioms actualInfinity_leading
end RR1296D3InfinityFormalSection
