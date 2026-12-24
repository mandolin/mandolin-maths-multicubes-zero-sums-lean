import RR1296D3InfinityLaurent
namespace RR1296D3InfinityLaurentExact
open RR1296D3InfinityLaurent RR1296D3InfinityActualBranch
open RR1296D3InfinityLeadingNonCancellation RR1296D3InfinityFormalSection
open HahnSeries
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K]
noncomputable def affineS : LaurentSeries K := single (-1:ℤ) 1
noncomputable def affineZ (W : PowerSeries K) : LaurentSeries K :=
  single (-2:ℤ) 1 * (W : LaurentSeries K)
theorem actual_monomial (c : K) (a b : Nat) (W : PowerSeries K) :
    single (-(a:ℤ)-2*b) c * (W : LaurentSeries K)^b =
      single (0:ℤ) c * affineS^a * (affineZ W)^b := by
  unfold affineS affineZ
  rw [mul_pow, single_pow, single_pow,←mul_assoc, single_mul_single,single_mul_single]
  simp only [one_pow,mul_one,zero_add]
  congr 2
  simp [zsmul_eq_mul]
  ring
theorem explicit_raw_substitution (m : Nat) (p : Fin 3 → Polynomial K) (W : PowerSeries K) :
    rawAt m p W = ∑ j : Fin 3, ∑ a : Fin (m-2*j.val+1),
      single (0:ℤ) ((p j).coeff a.val) * affineS^a.val * (affineZ W)^j.val := by
  unfold rawAt
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  exact actual_monomial _ _ _ _
variable [CharZero K] [IsAlgClosed K]
theorem exact_pole_in_some_actual_infinity (m : Nat) (hm : 4 ≤ m) (p : Fin 3 → Polynomial K)
    (h : ∃ j : Fin 3, (p j).coeff (m-2*j.val)≠0) :
    ∃ a ∈ (infinityResiduePoly (K:=K)).roots, ∃ W : PowerSeries K,
      PowerSeries.constantCoeff W=a ∧
      PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6 ∧
      (rawAt m p W).coeff (-(m:ℤ))≠0 ∧
      (∀ k : ℤ, k< -(m:ℤ) → (rawAt m p W).coeff k=0) := by
  obtain ⟨a,ha,han⟩ := weighted_top_nonzero p m h
  obtain ⟨W,hW,_⟩ := infinity_branch a ha
  refine ⟨a,ha,W,hW.1,hW.2,?_,no_lower_coeff m hm p W⟩
  rwa [normalization_coeff m hm,actualInfinity_leading,hW.1]
#print axioms actual_monomial
#print axioms explicit_raw_substitution
#print axioms exact_pole_in_some_actual_infinity
end RR1296D3InfinityLaurentExact
