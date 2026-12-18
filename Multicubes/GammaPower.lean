import Multicubes.GammaOffset
namespace Multicubes
variable {R : Type*} [CommRing R]
theorem gamma_second_power (n H S Z Q v m A B : R) (k : ℕ)
    (h : 4*Z^3-S^6+H^6=n*Q)
    (hl : v^3*Q+3*((-S^2*v)^2*A+(H^2*v)^2*B)=0) :
    (-((-S^2*v+m*A)^3+(H^2*v+m*B)^3)+v^3*Q*(n-m)-4*(Z*v)^3)^k =
    m^(2*k)*(gammaCubicQuot m (-S^2*v) (H^2*v) A B)^k := by
  rw [gamma_corrected_second n H S Z Q v m A B h hl, mul_pow, ← pow_mul]
end Multicubes
