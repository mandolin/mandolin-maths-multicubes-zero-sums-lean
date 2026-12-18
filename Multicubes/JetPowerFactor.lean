import Multicubes.SlotCorrection
namespace Multicubes
variable {R : Type*} [CommRing R]
theorem quotient_power {m a q : R} (h : a = m*q) (n : ℕ) :
    a^n = m^n*q^n := by rw [h, mul_pow]
theorem quotient_product {m a b q r : R} {j k : ℕ}
    (ha : a = m^j*q) (hb : b = m^k*r) :
    a*b = m^(j+k)*(q*r) := by rw [ha,hb,pow_add]; ring
end Multicubes
