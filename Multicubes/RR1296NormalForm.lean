import Multicubes.RR1296TargetMap
namespace Multicubes
theorem rrU_pow_reduce (n : ℕ) :
    rrU ^ n = 2 ^ (n / 3) * rrU ^ (n % 3) := by
  calc
    rrU ^ n = rrU ^ (3 * (n / 3) + n % 3) := by
      congr 1
      omega
    _ = 2 ^ (n / 3) * rrU ^ (n % 3) := by
      rw [pow_add, pow_mul, rrU_cube]

theorem rrI_pow_reduce (n : ℕ) :
    rrI ^ n = (-1) ^ (n / 2) * rrI ^ (n % 2) := by
  calc
    rrI ^ n = rrI ^ (2 * (n / 2) + n % 2) := by
      congr 1
      omega
    _ = (-1) ^ (n / 2) * rrI ^ (n % 2) := by
      rw [pow_add, pow_mul, rrI_square]

theorem rrMonomial_reduce (a : ℤ) (m n : ℕ) :
    (a : RRIntegralRing) * rrU ^ m * rrI ^ n =
      ((a * 2 ^ (m / 3) * (-1) ^ (n / 2) : ℤ) : RRIntegralRing) *
        rrU ^ (m % 3) * rrI ^ (n % 2) := by
  rw [rrU_pow_reduce m, rrI_pow_reduce n]
  push_cast
  ring
end Multicubes
