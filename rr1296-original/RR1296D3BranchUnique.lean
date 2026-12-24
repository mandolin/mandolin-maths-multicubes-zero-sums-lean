import Multicubes.RR1296D3Construct
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

open PowerSeries RR1296D3QuarticJets

namespace RR1296D3BranchUnique

theorem cube_eq_of_same_nonzero_residue {K : Type*} [Field K]
    (c : K) (h3 : (3 : K) ≠ 0) (hc : c ≠ 0)
    (Z W : PowerSeries K) (hz : constantCoeff Z = c)
    (hw : constantCoeff W = c) (he : Z^3 = W^3) : Z = W := by
  have hu : IsUnit (Z^2 + Z*W + W^2) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp only [map_add, map_mul, map_pow, hz, hw]
    rw [show c^2 + c*c + c^2 = 3*c^2 by ring]
    exact (mul_ne_zero h3 (pow_ne_zero _ hc)).isUnit
  have hm : (Z-W)*(Z^2 + Z*W + W^2) = 0 := by
    calc
      _ = Z^3-W^3 := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hu.ne_zero)

theorem actual_curve_series_exists_unique {K : Type*} [Field K] (a c : K)
    (h3 : (3 : K) ≠ 0) (h4 : (4 : K) ≠ 0) (hc : c ≠ 0)
    (ha : 4*c^3 = a^6-1) :
    ∃! Z : PowerSeries K, constantCoeff Z = c ∧ C (4:K)*Z^3 = localS a^6-1 := by
  obtain ⟨Z, hz, hZ⟩ := RR1296D3Construct.actual_curve_series_exists a c h3 h4 hc ha
  refine ⟨Z, ⟨hz, hZ⟩, ?_⟩
  intro W hw
  apply cube_eq_of_same_nonzero_residue c h3 hc W Z hw.1 hz
  exact mul_left_cancel₀ (by simp [h4] : C (4:K) ≠ 0) (hw.2.trans hZ.symm)

#print axioms actual_curve_series_exists_unique
end RR1296D3BranchUnique
