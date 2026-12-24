import RR1296D3ActualBlockDivisorVanish
namespace RR1296D3DisjointDivisorSum
open RR1296D3RealSchemeGlue RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualPointwiseStalk RR1296D3ActualBlockDivisorVanish
open scoped BigOperators
universe u v
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable (p : ActualAffine K) (q : InfinityAffine K)
theorem disjoint_divisor_add_iff (E F : ↥(actualCurve K) →₀ ℤ) (h : ∀ z, E z=0 ∨ F z=0) :
    divisorStalkVanish p q (E+F) ↔ divisorStalkVanish p q E ∧ divisorStalkVanish p q F := by
  constructor
  · intro H; constructor
    · intro z
      rcases h z with he|hf
      · rw [he]; exact pointwiseStalkVanish_zero p q z
      · have HH := H z; simpa only [Finsupp.add_apply,hf,add_zero] using HH
    · intro z
      rcases h z with he|hf
      · have HH := H z; simpa only [Finsupp.add_apply,he,zero_add] using HH
      · rw [hf]; exact pointwiseStalkVanish_zero p q z
  · rintro ⟨HE,HF⟩ z
    rcases h z with he|hf
    · simpa only [Finsupp.add_apply,he,zero_add] using HF z
    · simpa only [Finsupp.add_apply,hf,add_zero] using HE z
variable {I : Type v}
theorem disjoint_divisor_sum_iff (s : Finset I) (E : I → ↥(actualCurve K) →₀ ℤ)
    (h : ∀ i∈s, ∀ j∈s, i≠j → ∀ z, E i z=0 ∨ E j z=0) :
    divisorStalkVanish p q (∑ i∈s,E i) ↔ ∀ i∈s, divisorStalkVanish p q (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divisorStalkVanish,pointwiseStalkVanish_zero]
  | @insert i s hi ih =>
    have h' : ∀ j∈s, ∀ k∈s, j≠k → ∀ z, E j z=0 ∨ E k z=0 := fun j hj k hk hne => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne
    have H : ∀ z, E i z=0 ∨ (∑ j∈s,E j) z=0 := by
      intro z
      by_cases hz : E i z=0
      · exact Or.inl hz
      · right
        have hh : ∀ j∈s, E j z=0 := by
          intro j hj
          exact (h i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) (fun H => hi (H ▸ hj)) z).resolve_left hz
        simp [Finsupp.sum_apply, Finset.sum_eq_zero hh]
    rw [Finset.sum_insert hi,disjoint_divisor_add_iff p q _ _ H,ih h']
    simp
#print axioms disjoint_divisor_sum_iff
end RR1296D3DisjointDivisorSum
