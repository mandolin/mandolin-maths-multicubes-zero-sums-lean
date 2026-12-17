import Multicubes.V3Labels
namespace Multicubes

def signedResidue (x : ℤ) : ℤ :=
  if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1

theorem signedResidue_bounds (x : ℤ) :
    -1 ≤ signedResidue x ∧ signedResidue x ≤ 1 := by
  unfold signedResidue
  split
  · norm_num
  · split <;> norm_num

theorem cube_signed_mod9 (x : ℤ) :
    x^3 % 9 = signedResidue x % 9 := by
  have h : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨
      x % 9 = 3 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  have h3 : x % 3 = (x % 9) % 3 := by omega
  have hp : x^3 % 9 = (x % 9)^3 % 9 := by
    simp [pow_succ, Int.mul_emod]
  rw [hp]
  unfold signedResidue
  rw [h3]
  rcases h with h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem five_signed_balance (a b c d e : ℤ)
    (h : a^3+b^3+c^3+d^3+e^3 = 0) :
    signedResidue a+signedResidue b+signedResidue c+
      signedResidue d+signedResidue e = 0 := by
  have ha := cube_signed_mod9 a
  have hb := cube_signed_mod9 b
  have hc := cube_signed_mod9 c
  have hd := cube_signed_mod9 d
  have he := cube_signed_mod9 e
  have ba := signedResidue_bounds a
  have bb := signedResidue_bounds b
  have bc := signedResidue_bounds c
  have bd := signedResidue_bounds d
  have be := signedResidue_bounds e
  omega

end Multicubes
