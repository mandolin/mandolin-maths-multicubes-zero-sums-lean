import Multicubes.SlotCorrection
namespace Multicubes
theorem delta_tangent_recovery (e s A B : ℤ)
    (hc : IsCoprime e s) (h : e*B=s*A) :
    ∃ r : ℤ, A=r*e ∧ B=r*s := by
  obtain ⟨u,v,huv⟩ := hc
  refine ⟨u*A+v*B, ?_, ?_⟩
  · linear_combination -A*huv-v*h
  · linear_combination -B*huv+u*h
end Multicubes
