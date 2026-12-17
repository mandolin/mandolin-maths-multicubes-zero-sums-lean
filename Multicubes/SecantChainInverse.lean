import Multicubes.SecantChain
namespace Multicubes

def reverseFactor {n : ℕ} (ys : List (Fin n → ℤ)) (x : Fin n → ℤ) : ℤ :=
  match ys with
  | [] => 1
  | y :: zs => reverseFactor zs (secant x y)^2 * mixed y x^3

theorem scaledPoint_mul {n : ℕ} (a b : ℤ) (x : Fin n → ℤ) :
    scaledPoint a (scaledPoint b x) = scaledPoint (a*b) x := by
  funext i
  simp only [scaledPoint]
  ring

theorem secantChain_append {n : ℕ} (ys zs : List (Fin n → ℤ)) (x : Fin n → ℤ) :
    secantChain (ys ++ zs) x = secantChain zs (secantChain ys x) := by
  simp [secantChain, List.foldl_append]

theorem secantChain_reverse {n : ℕ} (ys : List (Fin n → ℤ)) (x : Fin n → ℤ)
    (hy : ∀ y ∈ ys, cubeSum y = 0) :
    secantChain ys.reverse (secantChain ys x) = scaledPoint (reverseFactor ys x) x := by
  induction ys generalizing x with
  | nil =>
    funext i
    simp [secantChain, reverseFactor, scaledPoint]
  | cons y zs ih =>
    have hz : ∀ z ∈ zs, cubeSum z = 0 := by
      intro z hz
      exact hy z (by simp [hz])
    have hy0 := hy y (by simp)
    rw [List.reverse_cons, secantChain_append]
    change secant (secantChain zs.reverse (secantChain zs (secant x y))) y = _
    rw [ih (secant x y) hz, secant_scaled, secant_involution_scaled x y hy0]
    change scaledPoint (reverseFactor zs (secant x y)^2)
      (scaledPoint (mixed y x^3) x) = _
    rw [scaledPoint_mul]
    rfl

end Multicubes
