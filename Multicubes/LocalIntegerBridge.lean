import Multicubes.LocalNormalize
namespace Multicubes

def residueNat (m : ℕ) (x : ℤ) : ℕ := (x % (m : ℤ)).toNat

theorem residueNat_bound (m : ℕ) (hm : 0 < m) (x : ℤ) :
    residueNat m x < m := by
  unfold residueNat
  exact (Int.toNat_lt_of_ne_zero (Nat.ne_of_gt hm)).2
    (Int.emod_lt_of_pos x (by exact_mod_cast hm))

theorem residueNat_congr (m : ℕ) (hm : 0 < m) (x : ℤ) :
    x ≡ (residueNat m x : ℤ) [ZMOD (m : ℤ)] := by
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold residueNat Int.ModEq
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x hmz), Int.emod_emod]

theorem integer_two_witness (a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0)
    (hn : normalized 2 ([a,b,c,d,e].map (residueNat 8)) = true) :
    ∃ w ∈ twoWitnessRows,
      checkWitnessRow 2 ([a,b,c,d,e].map (residueNat 8)) w = true := by
  simp only [List.map_cons, List.map_nil] at hn ⊢
  apply two_bounded_witness
  all_goals try exact residueNat_bound 8 (by decide) _
  · exact hn
  · have hc := five_cubes_modEq 8 a b c d e
      (residueNat 8 a) (residueNat 8 b) (residueNat 8 c)
      (residueNat 8 d) (residueNat 8 e)
      (residueNat_congr 8 (by decide) a)
      (residueNat_congr 8 (by decide) b)
      (residueNat_congr 8 (by decide) c)
      (residueNat_congr 8 (by decide) d)
      (residueNat_congr 8 (by decide) e)
    rw [h] at hc
    have hz : (0 : ℤ) ≡ ((residueNat 8 a^3+residueNat 8 b^3+
      residueNat 8 c^3+residueNat 8 d^3+residueNat 8 e^3 : ℕ) : ℤ) [ZMOD 8] := by
      exact_mod_cast hc
    exact (Int.natCast_modEq_iff.mp hz).symm

end Multicubes
