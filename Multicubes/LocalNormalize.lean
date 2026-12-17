import Multicubes.LocalReduction
namespace Multicubes

theorem odd_inverse_mod8 (a : ℤ) (ha : a % 2 = 1) :
    a*a ≡ 1 [ZMOD 8] := by
  have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  change (a*a)%8 = 1%8
  rw [Int.mul_emod]
  rcases h with h|h|h|h <;> rw [h] <;> norm_num

theorem unit_inverse_mod3 (a : ℤ) (ha : a % 3 ≠ 0) :
    a*a ≡ 1 [ZMOD 3] := by
  have h : a % 3 = 1 ∨ a % 3 = 2 := by omega
  change (a*a)%3 = 1%3
  rw [Int.mul_emod]
  rcases h with h|h <;> rw [h] <;> norm_num

theorem five_cubes_modEq (m a b c d e A B C D E : ℤ)
    (ha : a ≡ A [ZMOD m]) (hb : b ≡ B [ZMOD m])
    (hc : c ≡ C [ZMOD m]) (hd : d ≡ D [ZMOD m])
    (he : e ≡ E [ZMOD m]) :
    a^3+b^3+c^3+d^3+e^3 ≡ A^3+B^3+C^3+D^3+E^3 [ZMOD m] :=
  ((((ha.pow 3).add (hb.pow 3)).add (hc.pow 3)).add (hd.pow 3)).add (he.pow 3)

theorem five_scale_zero (s a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0) :
    (s*a)^3+(s*b)^3+(s*c)^3+(s*d)^3+(s*e)^3 = 0 := by
  calc
    _ = s^3*(a^3+b^3+c^3+d^3+e^3) := by ring
    _ = 0 := by rw [h, mul_zero]

end Multicubes
