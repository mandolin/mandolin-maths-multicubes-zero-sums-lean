import Multicubes.DeltaAffineEquiv
namespace Multicubes
theorem delta_unscaled_iff (e s a b : ℤ) (hc : IsCoprime e s) :
    e*b-s*a=0 ↔ ∃ k : ℤ, a=k*e ∧ b=k*s := by
  constructor
  · intro h
    apply delta_tangent_recovery e s a b hc
    omega
  · rintro ⟨k,rfl,rfl⟩
    ring
end Multicubes
