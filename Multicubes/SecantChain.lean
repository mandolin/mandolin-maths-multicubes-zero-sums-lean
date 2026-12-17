import Multicubes.SecantInverse
namespace Multicubes

def scaledPoint {n : ℕ} (s : ℤ) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i => s*x i

theorem mixed_scaled_right {n : ℕ} (x y : Fin n → ℤ) (s : ℤ) :
    mixed y (scaledPoint s x) = s*mixed y x := by
  unfold mixed scaledPoint
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mixed_scaled_left {n : ℕ} (x y : Fin n → ℤ) (s : ℤ) :
    mixed (scaledPoint s x) y = s^2*mixed x y := by
  unfold mixed scaledPoint
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem secant_scaled {n : ℕ} (x y : Fin n → ℤ) (s : ℤ) :
    secant (scaledPoint s x) y = scaledPoint (s^2) (secant x y) := by
  funext i
  change mixed y (scaledPoint s x)* (s*x i) +
    (-mixed (scaledPoint s x) y)*y i =
    s^2*(mixed y x*x i+(-mixed x y)*y i)
  rw [mixed_scaled_right, mixed_scaled_left]
  ring

def secantChain {n : ℕ} (ys : List (Fin n → ℤ)) (x : Fin n → ℤ) : Fin n → ℤ :=
  ys.foldl secant x

theorem secantChain_zero {n : ℕ} (ys : List (Fin n → ℤ)) (x : Fin n → ℤ)
    (hx : cubeSum x = 0) (hy : ∀ y ∈ ys, cubeSum y = 0) :
    cubeSum (secantChain ys x) = 0 := by
  induction ys generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    apply ih (secant x y)
    · exact secant_zero x y hx (hy y (by simp))
    · intro z hz
      exact hy z (by simp [hz])

theorem two_center_reverse {n : ℕ} (x y z : Fin n → ℤ)
    (hy : cubeSum y = 0) (hz : cubeSum z = 0) :
    secant (secant (secant (secant x y) z) z) y =
      scaledPoint ((mixed z (secant x y)^3)^2 * mixed y x^3) x := by
  rw [secant_involution_scaled (secant x y) z hz]
  change secant (scaledPoint (mixed z (secant x y)^3) (secant x y)) y = _
  rw [secant_scaled, secant_involution_scaled x y hy]
  funext i
  simp only [scaledPoint]
  ring

end Multicubes
