import RR1296D3InfinityAffineRaw
namespace RR1296D3ActualAffinePoleSpace
open Polynomial D3Isolated RR1296D3ActualAffineNormalForm RR1296D3ActualBoundedNormalForm
open RR1296D3InfinityAffineMap RR1296D3InfinityAffineRaw RR1296D3InfinityPoleIff
open RR1296D3InfinityLeadingNonCancellation
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def poleBound (n : Nat) (p : ActualAffine K) : Prop :=
  ∀ a ∈ (infinityResiduePoly (K:=K)).roots, ∀ W : PowerSeries K,
      PowerSeries.constantCoeff W=a →
      ∀ hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6,
      ∀ k : ℤ, k< -(n:ℤ) → (actualAffineToLaurent W hW p).coeff k=0
theorem automatic_cap (n : Nat) (p : Fin 3 → Polynomial K) :
    ∃ m : Nat, n ≤ m ∧ capped m p := by
  let m := n+4+∑ j : Fin 3, (p j).natDegree
  refine ⟨m,by dsimp [m]; omega,?_⟩
  intro j a ha
  have H : (p j).natDegree ≤ ∑ k : Fin 3, (p k).natDegree :=
    Finset.single_le_sum (fun k _ => Nat.zero_le ((p k).natDegree)) (Finset.mem_univ j)
  have hj := j.isLt
  dsimp [m] at ha
  exact coeff_eq_zero_of_natDegree_lt (by omega)
theorem poleBound_iff (n : Nat) (hn : 4 ≤ n) (p : ActualAffine K) :
    poleBound n p ↔ capped n (normalEquiv p) := by
  obtain ⟨m,hnm,hm⟩ := automatic_cap n (normalEquiv p)
  exact (actual_affine_pole_iff n m hn hnm p hm).symm
noncomputable def poleSpaceEquiv (n : Nat) (hn : 4 ≤ n) :
    cappedNormalForms (K:=K) n ≃ {p : ActualAffine K // poleBound n p} where
  toFun v := ⟨normalEquiv.symm v.val,(poleBound_iff n hn _).mpr (by
    rw [LinearEquiv.apply_symm_apply]; exact v.property)⟩
  invFun p := ⟨normalEquiv p.val,(poleBound_iff n hn _).mp p.property⟩
  left_inv v := by apply Subtype.ext; exact LinearEquiv.apply_symm_apply _ _
  right_inv v := by apply Subtype.ext; exact LinearEquiv.symm_apply_apply _ _
noncomputable def actualColumnPoleSpaceEquiv (b : RRLabel) :
    (Fin (rrColumnCount (rrN b)) → K) ≃ {p : ActualAffine K // poleBound (rrN b) p} :=
  (actualCappedEquiv b).trans (poleSpaceEquiv (rrN b) (RR1296D3ActualMonomialBasis.actual_rrN_bound b))
theorem actualColumnPoleSpace_value (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) :
    (actualColumnPoleSpaceEquiv b v).val =
      ∑ j : Fin 3, algebraMap (Polynomial K) (ActualAffine K) ((actualCappedEquiv b v).val j) *
        (AdjoinRoot.root (actualCurvePoly (K:=K)))^j.val := by
  change normalEquiv.symm (actualCappedEquiv b v).val = _
  exact normalEquiv_symm _
#print axioms poleBound_iff
#print axioms poleSpaceEquiv
#print axioms actualColumnPoleSpaceEquiv
#print axioms actualColumnPoleSpace_value
end RR1296D3ActualAffinePoleSpace
