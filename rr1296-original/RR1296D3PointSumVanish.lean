import RR1296D3ActualPointDivisor
namespace RR1296D3PointSumVanish
open RR1296D3RealSchemeGlue RR1296D3ActualPointDivisor
open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u v
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {α : Type v}
theorem pointSum_coeff (s : Finset α) (f : ∀ a∈s, actualCurve K) (n : ℤ) (q : actualCurve K) :
    pointSum s f n q= ∑ a : s, if f a.val a.property=q then n else 0 := by
  classical
  simp [pointSum,pointDiv,Finsupp.single_apply,Finsupp.sum_apply]
theorem pointSum_at_injective (s : Finset α) (f : ∀ a∈s, actualCurve K) (n : ℤ)
    (hf : Function.Injective (fun a : s => f a.val a.property)) (a : s) :
    pointSum s f n (f a.val a.property)=n := by
  classical
  rw [pointSum_coeff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    have H : f b.val b.property≠f a.val a.property := fun h => hba (hf h)
    simp [H]
  · simp
theorem pointSum_outside (s : Finset α) (f : ∀ a∈s, actualCurve K) (n : ℤ) (q : actualCurve K)
    (hq : ∀ a : s, f a.val a.property≠q) : pointSum s f n q=0 := by
  classical
  rw [pointSum_coeff]
  simp [hq]
theorem pointSum_condition_iff (s : Finset α) (f : ∀ a∈s, actualCurve K) (n : ℕ)
    (hf : Function.Injective (fun a : s => f a.val a.property))
    (V : actualCurve K → ℕ → Prop) (h0 : ∀ q, V q 0) :
    (∀ a : s, V (f a.val a.property) n) ↔ ∀ q, V q ((pointSum s f (n:ℤ) q).toNat) := by
  constructor
  · intro H q
    by_cases hq : ∃ a : s, f a.val a.property=q
    · obtain ⟨a,rfl⟩ := hq
      rw [pointSum_at_injective s f _ hf a,Int.toNat_natCast]
      exact H a
    · have hh : ∀ a : s, f a.val a.property≠q := fun a e=>hq ⟨a,e⟩
      rw [pointSum_outside s f _ q hh]
      exact h0 q
  · intro H a
    have HH := H (f a.val a.property)
    rw [pointSum_at_injective s f _ hf a,Int.toNat_natCast] at HH
    exact HH
#print axioms pointSum_condition_iff
end RR1296D3PointSumVanish
