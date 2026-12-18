import Multicubes.JetPowerFactor
namespace Multicubes
variable {R : Type*} [CommRing R]
theorem delta_tangent_power (m l k e s E S r : R) (n : ℕ) :
    ((l*e+m*E)*(l^2*k*s+m*(l*k*S+r*s))-
    (l*s+m*S)*(l^2*k*e+m*(l*k*E+r*e)))^n =
    m^(2*n)*(r*(E*s-S*e))^n := by
  rw [delta_tangent_quotient]
  simp only [mul_pow, ← pow_mul]
  ring
end Multicubes
