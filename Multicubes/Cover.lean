import Multicubes.Basic

namespace Multicubes

abbrev PolyMap (r n : ℕ) := Fin n → MvPolynomial (Fin r) ℤ

noncomputable def evaluate {r n : ℕ} (F : PolyMap r n) (t : Fin r → ℤ) :
    Fin n → ℤ := fun i => MvPolynomial.eval t (F i)

def IsZeroMap {r n : ℕ} (F : PolyMap r n) : Prop :=
  ∑ i, (F i)^3 = 0

theorem evaluate_sound {r n : ℕ} (F : PolyMap r n)
    (h : IsZeroMap F) (t : Fin r → ℤ) :
    cubeSum (evaluate F t) = 0 := by
  have he := congrArg (fun p : MvPolynomial (Fin r) ℤ =>
    MvPolynomial.eval t p) h
  simpa [IsZeroMap, cubeSum, evaluate, map_sum, map_pow] using he

def ExactCover {n k : ℕ} (r : Fin k → ℕ)
    (F : (j : Fin k) → PolyMap (r j) n) : Prop :=
  (∀ j, IsZeroMap (F j)) ∧
  (∀ x : Fin n → ℤ, cubeSum x = 0 →
    ∃ j : Fin k, ∃ t : Fin (r j) → ℤ, evaluate (F j) t = x)

def HasExactCover (n : ℕ) : Prop :=
  ∃ k : ℕ, ∃ r : Fin k → ℕ,
    ∃ F : (j : Fin k) → PolyMap (r j) n, ExactCover r F

theorem exactCover_iff_image {n k : ℕ} {r : Fin k → ℕ}
    {F : (j : Fin k) → PolyMap (r j) n}
    (h : ExactCover r F) (x : Fin n → ℤ) :
    cubeSum x = 0 ↔
      ∃ j : Fin k, ∃ t : Fin (r j) → ℤ, evaluate (F j) t = x := by
  constructor
  · exact h.2 x
  · rintro ⟨j, t, rfl⟩
    exact evaluate_sound (F j) (h.1 j) t

end Multicubes
