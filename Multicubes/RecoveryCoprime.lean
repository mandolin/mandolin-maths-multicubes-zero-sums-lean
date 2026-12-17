import Multicubes.SecantBezout
import Mathlib.RingTheory.Int.Basic
namespace Multicubes

theorem recoveryGCD_nonneg (ds : List ℤ) : 0 ≤ recoveryGCD ds := by
  cases ds <;> simp [recoveryGCD]

theorem recoveryGCD_dvd_member (ds : List ℤ) (d : ℤ) (hd : d ∈ ds) :
    recoveryGCD ds ∣ d := by
  induction ds with
  | nil => simp at hd
  | cons a ts ih =>
    rcases List.mem_cons.mp hd with h|h
    · subst d
      exact Int.gcd_dvd_left _ _
    · exact dvd_trans (Int.gcd_dvd_right _ _) (ih h)

theorem recoveryGCD_one_of_avoidance (ds : List ℤ)
    (h : ∀ p : ℤ, Prime p → ∃ d ∈ ds, ¬ p ∣ d) :
    recoveryGCD ds = 1 := by
  by_contra hn
  have ha : (recoveryGCD ds).natAbs ≠ 1 := by
    intro he
    have hp := recoveryGCD_nonneg ds
    omega
  obtain ⟨p,hp,hd⟩ := Int.exists_prime_and_dvd ha
  obtain ⟨d,hm,hnd⟩ := h p hp
  exact hnd (dvd_trans hd (recoveryGCD_dvd_member ds d hm))

theorem recoverChainCombination_of_prime_avoidance {n : ℕ}
    (ys : List (List (Fin n → ℤ))) (x : Fin n → ℤ)
    (hy : ∀ z ∈ ys, ∀ y ∈ z, cubeSum y = 0)
    (hp : ∀ p : ℤ, Prime p → ∃ z ∈ ys, ∀ b ∈ chainPolars z x, ¬ p ∣ b) :
    recoverChainCombination ys x = x := by
  apply recoverChainCombination_exact ys x hy
  apply recoveryGCD_one_of_avoidance
  intro p hprime
  obtain ⟨z,hz,hb⟩ := hp p hprime
  exact ⟨reverseFactor z x, List.mem_map.mpr ⟨z,hz,rfl⟩,
    (reverseFactor_prime_avoidance p hprime z x).2 hb⟩

end Multicubes
