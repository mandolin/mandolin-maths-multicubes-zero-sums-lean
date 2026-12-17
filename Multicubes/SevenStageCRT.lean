import Multicubes.RecoveryCoprime
namespace Multicubes
open Finset
variable {R : Type*} [CommRing R]

def crtWeight (M k : Fin 9 → R) (i : Fin 9) : R :=
  k i * ∏ s ∈ univ.erase i, M s

def crtShared (M k : Fin 9 → R) (z : Fin 9 → R) (xi : R) (d : ℕ) : R :=
  (∑ i, crtWeight M k i ^ d * z i) + xi * ∏ s, M s

theorem crtWeight_factor (M k : Fin 9 → R) (i h : Fin 9) (hne : h ≠ i) :
    crtWeight M k h = M i * (k h * ∏ s ∈ (univ.erase h).erase i, M s) := by
  have hi : i ∈ (univ : Finset (Fin 9)).erase h := by simp [Ne.symm hne]
  unfold crtWeight
  rw [← Finset.mul_prod_erase _ _ hi]
  ring

theorem crtShared_offset (M k z : Fin 9 → R) (xi : R) (d : ℕ)
    (hd : 0 < d) (i : Fin 9) :
    crtShared M k z xi d = crtWeight M k i ^ d * z i +
      M i * (xi * (∏ s ∈ univ.erase i, M s) +
        M i ^ (d-1) * ∑ h ∈ univ.erase i,
          (k h * ∏ s ∈ (univ.erase h).erase i, M s)^d * z h) := by
  classical
  unfold crtShared
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  have hh : (∑ h ∈ univ.erase i, crtWeight M k h ^ d * z h) =
      M i ^ d * ∑ h ∈ univ.erase i,
        (k h * ∏ s ∈ (univ.erase h).erase i, M s)^d * z h := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hm
    rw [crtWeight_factor M k i h (Finset.ne_of_mem_erase hm), mul_pow]
    ring
  rw [hh]
  have he : d = (d-1)+1 := by omega
  conv_lhs => rw [show M i ^ d = M i ^ (d-1) * M i by
    conv_lhs => rw [he]
    exact pow_succ _ _]
  ring

def sevenStageDegrees : Fin 12 → ℕ := ![1,1,2,2,1,1,3,2,1,1,1,1]

theorem sevenStageDegrees_pos (j : Fin 12) : 0 < sevenStageDegrees j := by
  fin_cases j <;> decide

end Multicubes
