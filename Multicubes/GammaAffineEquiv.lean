import Multicubes.GammaAffine
namespace Multicubes
theorem gamma_affine_iff (H S A B a b : ℤ)
    (hc : IsCoprime (S^4) (H^4)) :
    S^4*A+H^4*B=S^4*a+H^4*b ↔
      ∃ r : ℤ, A=a+H^4*r ∧ B=b-S^4*r := by
  constructor
  · exact gamma_affine_recovery H S A B a b hc
  · rintro ⟨r,hr,hs⟩
    rw [hr,hs]
    ring
end Multicubes
