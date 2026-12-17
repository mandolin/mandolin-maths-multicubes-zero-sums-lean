import Multicubes.LocalThreeBridge
namespace Multicubes

theorem residue_scaled_unit (m : ℕ) (hm : 1 < m) (a : ℤ)
    (h : a*a ≡ 1 [ZMOD (m : ℤ)]) :
    residueNat m (a*a) = 1 := by
  unfold residueNat
  change (a*a) % (m : ℤ) = 1 % (m : ℤ) at h
  rw [h, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hm)]
  rfl

theorem residue_scaled_zero (m : ℕ) (hm : 0 < m) (a b : ℤ)
    (h : b ≡ 0 [ZMOD (m : ℤ)]) :
    residueNat m (a*b) = 0 := by
  have hh := h.mul_left a
  unfold residueNat
  change (a*b) % (m : ℤ) = (a*0) % (m : ℤ) at hh
  rw [hh]
  simp

theorem two_first_unit_witness (a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0) (ha : a%2 = 1) :
    ∃ w ∈ twoWitnessRows,
      checkWitnessRow 2 ([a*a,a*b,a*c,a*d,a*e].map (residueNat 8)) w = true := by
  apply integer_two_witness
  · exact five_scale_zero a a b c d e h
  · have hu := residue_scaled_unit 8 (by decide) a (odd_inverse_mod8 a ha)
    simp [normalized, hu]

theorem three_first_unit_witness (a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0) (ha : a%3 ≠ 0) :
    ∃ w ∈ threeWitnessRows,
      checkWitnessRow 3 ([a*a,a*b,a*c,a*d,a*e].map (residueNat 3)) w = true := by
  apply integer_three_witness
  · exact five_scale_zero a a b c d e h
  · have hu := residue_scaled_unit 3 (by decide) a (unit_inverse_mod3 a ha)
    simp [normalized, hu]

end Multicubes
