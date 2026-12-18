import Multicubes.SlotCorrection
namespace Multicubes
theorem gamma_Q_choice (H S Q : ℤ)
    (hc : IsCoprime (S^4) (H^4)) (hq : (3:ℤ) ∣ Q) :
    ∃ a b : ℤ, Q = -3*(S^4*a+H^4*b) := by
  obtain ⟨u,v,huv⟩ := hc
  obtain ⟨q,hq⟩ := hq
  refine ⟨-q*u,-q*v,?_⟩
  rw [hq]
  linear_combination -3*q*huv
end Multicubes
