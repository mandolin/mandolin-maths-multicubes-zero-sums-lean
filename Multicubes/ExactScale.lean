import Multicubes.Composition

namespace Multicubes

theorem cancel_map_factor {r n : ℕ} (F : PolyMap r n)
    (q : MvPolynomial (Fin r) ℤ) (hq : q ≠ 0)
    (h : IsZeroMap (fun i => q * F i)) : IsZeroMap F := by
  unfold IsZeroMap at *
  simp only [mul_pow, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hq)

theorem factor_quotient_zero {r n : ℕ} (F G : PolyMap r n)
    (q : MvPolynomial (Fin r) ℤ) (hq : q ≠ 0)
    (hF : IsZeroMap F) (h : ∀ i, F i = q * G i) :
    IsZeroMap G := by
  apply cancel_map_factor G q hq
  have he : F = (fun i => q * G i) := funext h
  rw [← he]
  exact hF

theorem exact_scale_recovery {n : ℕ} (x y : Fin n → ℤ)
    (d : ℤ) (hd : d ≠ 0) (h : ∀ i, d * y i = d * x i) :
    y = x := by
  funext i
  have hz : d * (y i - x i) = 0 := by
    rw [mul_sub, h i, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)

theorem exact_cover_from_scaled_recovery {n k : ℕ}
    (r : Fin k → ℕ) (F : (j : Fin k) → PolyMap (r j) n)
    (hs : ∀ j, IsZeroMap (F j))
    (hr : ∀ x : Fin n → ℤ, cubeSum x = 0 →
      ∃ j : Fin k, ∃ t : Fin (r j) → ℤ, ∃ d : ℤ,
        d ≠ 0 ∧ ∀ i, d * evaluate (F j) t i = d * x i) :
    ExactCover r F := by
  refine ⟨hs, ?_⟩
  intro x hx
  obtain ⟨j, t, d, hd, h⟩ := hr x hx
  exact ⟨j, t, exact_scale_recovery x (evaluate (F j) t) d hd h⟩

end Multicubes
