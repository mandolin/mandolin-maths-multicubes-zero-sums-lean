import Multicubes.LocalIntegerBridge
namespace Multicubes

theorem signedResidue_indicator (x : ℤ) :
    signedResidue x =
      (if residueNat 3 x = 1 then (1 : ℤ) else 0) -
      (if residueNat 3 x = 2 then (1 : ℤ) else 0) := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h|h|h <;> simp [signedResidue, residueNat, h]

private theorem residue_count_sum (xs : List ℤ) :
    ((xs.map signedResidue).sum : ℤ) =
      ((xs.map (residueNat 3)).count 1 : ℤ) -
      ((xs.map (residueNat 3)).count 2 : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons]
    rw [ih, signedResidue_indicator]
    by_cases h1 : residueNat 3 x = 1 <;>
      by_cases h2 : residueNat 3 x = 2 <;>
      simp [h1, h2] <;> omega

theorem five_residue_balance (a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0) :
    let xs := [a,b,c,d,e].map (residueNat 3)
    xs.count 1 = xs.count 2 := by
  have hb := five_signed_balance a b c d e h
  have hc := residue_count_sum [a,b,c,d,e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc
  change ([a,b,c,d,e].map (residueNat 3)).count 1 =
    ([a,b,c,d,e].map (residueNat 3)).count 2
  simp only [List.map_cons, List.map_nil] at ⊢
  omega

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
