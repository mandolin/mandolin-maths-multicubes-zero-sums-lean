import Multicubes.LocalIntegerBridge
namespace Multicubes

theorem signedResidue_indicator (x : ℤ) :
    signedResidue x =
      (if residueNat 3 x = 1 then (1 : ℤ) else 0) -
      (if residueNat 3 x = 2 then (1 : ℤ) else 0) := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h|h|h <;> simp [signedResidue, residueNat, h]

theorem five_residue_balance (a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0) :
    let xs := [a,b,c,d,e].map (residueNat 3)
    xs.count 1 = xs.count 2 := by
  have hb := five_signed_balance a b c d e h
  simp only [signedResidue_indicator] at hb
  simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil]
  split_ifs at * <;> omega

theorem integer_three_witness (a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0)
    (hn : normalized 3 ([a,b,c,d,e].map (residueNat 3)) = true) :
    ∃ w ∈ threeWitnessRows,
      checkWitnessRow 3 ([a,b,c,d,e].map (residueNat 3)) w = true := by
  simp only [List.map_cons, List.map_nil] at hn ⊢
  apply three_bounded_witness
  all_goals try exact residueNat_bound 3 (by decide) _
  · exact hn
  · exact five_residue_balance a b c d e h

end Multicubes
