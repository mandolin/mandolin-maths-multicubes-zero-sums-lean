import Multicubes.GammaCoverage
import Multicubes.GammaAffineEquiv
namespace Multicubes
theorem gamma_Q_affine_choice (H S Q A B : ℤ)
    (hc : IsCoprime (S^4) (H^4))
    (h : Q = -3*(S^4*A+H^4*B)) :
    ∃ a b : ℤ, Q = -3*(S^4*a+H^4*b) ∧
      ∀ X Y : ℤ, Q = -3*(S^4*X+H^4*Y) →
        ∃ r : ℤ, X=a+H^4*r ∧ Y=b-S^4*r := by
  refine ⟨A,B,h,?_⟩
  intro X Y hh
  apply gamma_affine_recovery H S X Y A B hc
  omega
end Multicubes
