import RR1296D3InfinityFormalSection
import RR1296D3BranchUnique
namespace RR1296D3InfinityActualBranch
open Polynomial RR1296D3InfinityLeadingNonCancellation RR1296D3InfinityFormalSection
open PowerSeries RR1296D3QuarticJets
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem infinity_branch (a : K) (ha : a ∈ (infinityResiduePoly (K:=K)).roots) :
    ∃! W : PowerSeries K, constantCoeff W=a ∧ PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6 := by
  have hac := Polynomial.isRoot_of_mem_roots ha
  change (Polynomial.X^3-Polynomial.C (1/4:K)).eval a=0 at hac
  simp only [eval_sub,eval_pow,eval_X,eval_C] at hac
  have hcube := sub_eq_zero.mp hac
  have h0 : a ≠ 0 := by intro H; rw [H] at hcube; norm_num at hcube
  have he : (4:K)*(-a)^3=(0:K)^6-1 := by rw [neg_pow, hcube]; norm_num
  obtain ⟨Z,⟨hz,hZ⟩,_⟩ := RR1296D3BranchUnique.actual_curve_series_exists_unique
    (0:K) (-a) (by norm_num) (by norm_num) (neg_ne_zero.mpr h0) he
  refine ⟨-Z,⟨by simp [hz],?_⟩,?_⟩
  · have H : localS (0:K)=PowerSeries.X := by simp [localS]
    rw [H] at hZ
    calc
      PowerSeries.C (4:K)*(-Z)^3 = -(PowerSeries.C (4:K)*Z^3) := by ring
      _ = 1-PowerSeries.X^6 := by rw [hZ]; ring
  · intro W hw
    apply RR1296D3BranchUnique.cube_eq_of_same_nonzero_residue a (by norm_num) h0 W (-Z) hw.1 (by simp [hz])
    apply mul_left_cancel₀ (by simp : PowerSeries.C (4:K) ≠ 0)
    have H : localS (0:K)=PowerSeries.X := by simp [localS]
    rw [H] at hZ
    rw [hw.2]
    calc
      1-PowerSeries.X^6 = -(PowerSeries.C (4:K)*Z^3) := by rw [hZ]; ring
      _ = PowerSeries.C (4:K)*(-Z)^3 := by ring
theorem actual_top_has_unit_normalization (m : Nat) (p : Fin 3 → Polynomial K)
    (h : ∃ j : Fin 3, (p j).coeff (m-2*j.val)≠0) :
    ∃ a ∈ (infinityResiduePoly (K:=K)).roots, ∃ W : PowerSeries K,
      constantCoeff W=a ∧ PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6 ∧
      IsUnit (normalizedAt m p W) := by
  obtain ⟨a,ha,han⟩ := weighted_top_nonzero p m h
  obtain ⟨W,hW,_⟩ := infinity_branch a ha
  refine ⟨a,ha,W,hW.1,hW.2,?_⟩
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [actualInfinity_leading,hW.1]
  exact han.isUnit
#print axioms infinity_branch
#print axioms actual_top_has_unit_normalization
end RR1296D3InfinityActualBranch

