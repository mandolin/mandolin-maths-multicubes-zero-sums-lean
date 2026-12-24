import RR1296D3InfinityAffineMap
namespace RR1296D3InfinityAffineRaw
open Polynomial RR1296D3InfinityAffineMap RR1296D3InfinityLaurent RR1296D3InfinityLaurentExact
open RR1296D3InfinityPoleIff RR1296D3ActualAffineNormalForm RR1296D3InfinityLeadingNonCancellation
open HahnSeries
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K] [CharZero K]
theorem baseEval_expansion (p : Polynomial K) (n : Nat) (hn : p.natDegree<n) :
    baseEval p = ∑ a : Fin n, single (0:ℤ) (p.coeff a.val) * affineS^a.val := by
  have H := p.as_sum_range_C_mul_X_pow' hn
  calc
    baseEval p = baseEval (∑ a ∈ Finset.range n, Polynomial.C (p.coeff a)*Polynomial.X^a) := congrArg baseEval H
    _ = ∑ a ∈ Finset.range n, single (0:ℤ) (p.coeff a) * affineS^a := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul,map_pow]
      change (Polynomial.C (p.coeff a)).eval₂ (HahnSeries.C : K →+* LaurentSeries K) affineS *
        (Polynomial.X.eval₂ (HahnSeries.C : K →+* LaurentSeries K) affineS)^a = _
      rw [eval₂_C,eval₂_X]
      rfl
    _ = _ := by
      let f : Nat → LaurentSeries K := fun a => single (0:ℤ) (p.coeff a)*affineS^a
      change (∑ a ∈ Finset.range n, f a)=(∑ a : Fin n, f a.val)
      rw [Fin.sum_univ_eq_sum_range]
theorem actual_map_eq_raw (m : Nat) (hm : 4 ≤ m) (p : Fin 3 → Polynomial K)
    (hp : capped m p) (W : PowerSeries K)
    (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    actualAffineToLaurent W hW ((normalEquiv (K:=K)).symm p)=rawAt m p W := by
  rw [normal_form_image,explicit_raw_substitution]
  apply Finset.sum_congr rfl
  intro j _
  have hd : (p j).natDegree ≤ m-2*j.val := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro a ha
    have hj := j.isLt
    exact hp j a (by omega)
  rw [baseEval_expansion _ _ (by omega : (p j).natDegree<m-2*j.val+1),Finset.sum_mul]
variable [IsAlgClosed K]
theorem actual_affine_pole_iff (n m : Nat) (hn : 4 ≤ n) (hnm : n ≤ m)
    (p : ActualAffine K) (hp : capped m (normalEquiv p)) :
    capped n (normalEquiv p) ↔
      ∀ a ∈ (infinityResiduePoly (K:=K)).roots, ∀ W : PowerSeries K,
      PowerSeries.constantCoeff W=a →
      ∀ hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6,
      ∀ k : ℤ, k< -(n:ℤ) → (actualAffineToLaurent W hW p).coeff k=0 := by
  have hm : 4 ≤ m := hn.trans hnm
  have E (W : PowerSeries K) (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
      actualAffineToLaurent W hW p=rawAt m (normalEquiv p) W := by
    rw [←actual_map_eq_raw m hm _ hp W hW,LinearEquiv.symm_apply_apply]
  rw [pole_bound_iff n m hn hnm _ hp]
  constructor
  · intro h a ha W hw hW k hk
    rw [E W hW]
    exact h a ha W hw hW k hk
  · intro h a ha W hw hW k hk
    rw [← E W hW]
    exact h a ha W hw hW k hk
#print axioms baseEval_expansion
#print axioms actual_map_eq_raw
#print axioms actual_affine_pole_iff
end RR1296D3InfinityAffineRaw

