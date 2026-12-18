import Multicubes.DeltaAffine
namespace Multicubes
theorem delta_affine_iff (l k e s E S A B : ℤ)
    (hc : IsCoprime e s) :
    e*B-s*A+l*k*(E*s-S*e)=0 ↔
      ∃ r : ℤ, A=l*k*E+r*e ∧ B=l*k*S+r*s := by
  constructor
  · exact delta_affine_recovery l k e s E S A B hc
  · rintro ⟨r,hr,hs⟩
    rw [hr,hs]
    ring
end Multicubes
