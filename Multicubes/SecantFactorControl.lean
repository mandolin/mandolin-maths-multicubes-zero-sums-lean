import Multicubes.SecantChainInverse
namespace Multicubes

def chainPolars {n : ℕ} (ys : List (Fin n → ℤ)) (x : Fin n → ℤ) : List ℤ :=
  match ys with
  | [] => []
  | y :: zs => mixed y x :: chainPolars zs (secant x y)

theorem reverseFactor_prime_avoidance {n : ℕ} (p : ℤ) (hp : Prime p)
    (ys : List (Fin n → ℤ)) (x : Fin n → ℤ) :
    ¬ p ∣ reverseFactor ys x ↔ ∀ b ∈ chainPolars ys x, ¬ p ∣ b := by
  induction ys generalizing x with
  | nil =>
    simp [reverseFactor, chainPolars, hp.not_dvd_one]
  | cons y zs ih =>
    simp only [reverseFactor, chainPolars, List.mem_cons]
    have hpow (a : ℤ) (k : ℕ) (hk : k ≠ 0) :
        p ∣ a^k ↔ p ∣ a := by
      constructor
      · exact hp.dvd_of_dvd_pow
      · intro h
        exact dvd_trans h (dvd_pow_self a hk)
    rw [hp.dvd_mul, hpow _ 2 (by decide), hpow _ 3 (by decide)]
    rw [not_or, ih]
    constructor
    · rintro ⟨ht, hh⟩ b (hb | hb)
      · subst b
        exact hh
      · exact ht b hb
    · intro h
      exact ⟨fun b hb => h b (Or.inr hb), h _ (Or.inl rfl)⟩

theorem reverseFactor_nonzero_of_polars {n : ℕ}
    (ys : List (Fin n → ℤ)) (x : Fin n → ℤ)
    (h : ∀ b ∈ chainPolars ys x, b ≠ 0) :
    reverseFactor ys x ≠ 0 := by
  induction ys generalizing x with
  | nil => simp [reverseFactor]
  | cons y zs ih =>
    have hh : mixed y x ≠ 0 := h _ (by simp [chainPolars])
    have ht : ∀ b ∈ chainPolars zs (secant x y), b ≠ 0 := by
      intro b hb
      exact h b (by simp [chainPolars, hb])
    exact mul_ne_zero (pow_ne_zero _ (ih _ ht)) (pow_ne_zero _ hh)

end Multicubes
