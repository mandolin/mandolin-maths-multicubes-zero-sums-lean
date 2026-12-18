import Multicubes.DeltaRecovery
namespace Multicubes
theorem delta_affine_recovery (l k e s E S A B : ℤ)
    (hc : IsCoprime e s)
    (h : e*B-s*A+l*k*(E*s-S*e)=0) :
    ∃ r : ℤ, A=l*k*E+r*e ∧ B=l*k*S+r*s := by
  have hh : e*(B-l*k*S)=s*(A-l*k*E) := by linear_combination h
  obtain ⟨r,hr,hs⟩ := delta_tangent_recovery e s (A-l*k*E) (B-l*k*S) hc hh
  exact ⟨r,by linarith,by linarith⟩
end Multicubes
