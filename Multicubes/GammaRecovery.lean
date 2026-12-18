import Multicubes.SlotCorrection
namespace Multicubes
theorem gamma_kernel_recovery (H S A B : ℤ)
    (hc : IsCoprime (S^4) (H^4))
    (h : S^4*A+H^4*B=0) :
    ∃ r : ℤ, A=H^4*r ∧ B= -S^4*r := by
  obtain ⟨u,v,huv⟩ := hc
  refine ⟨v*A-u*B, ?_, ?_⟩
  · linear_combination -A*huv+u*h
  · linear_combination -B*huv+v*h
end Multicubes
