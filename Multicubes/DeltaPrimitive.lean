import Multicubes.DeltaUnscaled
namespace Multicubes
theorem delta_scaled_kernel (g e s a b : ℤ)
    (hg : g ≠ 0) (hc : IsCoprime e s)
    (h : (g*e)*b-(g*s)*a=0) :
    ∃ k : ℤ, a=k*e ∧ b=k*s := by
  apply (delta_unscaled_iff e s a b hc).mp
  have hh : g*(e*b-s*a)=0 := by linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left hg
end Multicubes
