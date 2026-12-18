import Multicubes.GammaRecovery
namespace Multicubes
theorem gamma_affine_recovery (H S A B a b : ℤ)
    (hc : IsCoprime (S^4) (H^4))
    (h : S^4*A+H^4*B=S^4*a+H^4*b) :
    ∃ r : ℤ, A=a+H^4*r ∧ B=b-S^4*r := by
  have hh : S^4*(A-a)+H^4*(B-b)=0 := by linear_combination h
  obtain ⟨r,hr,hs⟩ := gamma_kernel_recovery H S (A-a) (B-b) hc hh
  exact ⟨r,by linarith,by linarith⟩
end Multicubes
