import RR1296D3PointSumVanish
namespace RR1296D3PointFamilyVanish
open RR1296D3RealSchemeGlue RR1296D3ActualPointDivisor
open scoped BigOperators
universe u v
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {α : Type v} [Fintype α]
noncomputable def pointFamily (f : α → actualCurve K) (n : ℤ) : ↥(actualCurve K) →₀ ℤ := ∑ a, pointDiv (f a) n
theorem pointFamily_coeff (f : α → actualCurve K) (n : ℤ) (q : actualCurve K) :
    pointFamily f n q= ∑ a, @ite ℤ (f a=q) (Classical.propDecidable _) n 0 := by
  classical
  simp [pointFamily,pointDiv,Finsupp.single_apply]
theorem pointFamily_at_injective (f : α → actualCurve K) (n : ℤ) (hf : Function.Injective f) (a : α) :
    pointFamily f n (f a)=n := by
  classical
  rw [pointFamily_coeff,Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    have H : f b≠f a := fun h => hba (hf h)
    simp [H]
  · simp
theorem pointFamily_outside (f : α → actualCurve K) (n : ℤ) (q : actualCurve K) (hq : ∀ a, f a≠q) : pointFamily f n q=0 := by
  classical
  rw [pointFamily_coeff]; simp [hq]
theorem pointFamily_condition_iff (f : α → actualCurve K) (n : ℕ) (hf : Function.Injective f)
    (V : actualCurve K → ℕ → Prop) (h0 : ∀ q, V q 0) :
    (∀ a, V (f a) n) ↔ ∀ q, V q ((pointFamily f (n:ℤ) q).toNat) := by
  constructor
  · intro H q
    by_cases hq : ∃ a, f a=q
    · obtain ⟨a,rfl⟩ := hq
      rw [pointFamily_at_injective f _ hf a,Int.toNat_natCast]; exact H a
    · have hh : ∀ a, f a≠q := fun a h => hq ⟨a,h⟩
      rw [pointFamily_outside f _ q hh]; exact h0 q
  · intro H a
    have HH := H (f a)
    rw [pointFamily_at_injective f _ hf a,Int.toNat_natCast] at HH
    exact HH
#print axioms pointFamily_condition_iff
end RR1296D3PointFamilyVanish
