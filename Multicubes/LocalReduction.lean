import Multicubes.LocalCertificateUnion
namespace Multicubes

theorem residueTuples_mem (m a b c d e : ℕ)
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) (he : e < m) :
    [a,b,c,d,e] ∈ residueTuples m := by
  unfold residueTuples
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
  refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hd, ?_⟩
  exact List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩

theorem two_bounded_witness (a b c d e : ℕ)
    (ha : a < 8) (hb : b < 8) (hc : c < 8) (hd : d < 8) (he : e < 8)
    (hn : normalized 2 [a,b,c,d,e] = true)
    (hz : (a^3+b^3+c^3+d^3+e^3)%8 = 0) :
    ∃ w ∈ twoWitnessRows, checkWitnessRow 2 [a,b,c,d,e] w = true := by
  apply two_target_witness
  apply List.mem_filter.mpr
  refine ⟨residueTuples_mem 8 a b c d e ha hb hc hd he, ?_⟩
  simp [hn, List.sum_cons, ← Nat.add_assoc, hz]

theorem three_bounded_witness (a b c d e : ℕ)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (he : e < 3)
    (hn : normalized 3 [a,b,c,d,e] = true)
    (hz : ([a,b,c,d,e] : List ℕ).count 1 = ([a,b,c,d,e] : List ℕ).count 2) :
    ∃ w ∈ threeWitnessRows, checkWitnessRow 3 [a,b,c,d,e] w = true := by
  apply three_target_witness
  apply List.mem_filter.mpr
  exact ⟨residueTuples_mem 3 a b c d e ha hb hc hd he, by simp [hn, hz]⟩

end Multicubes
