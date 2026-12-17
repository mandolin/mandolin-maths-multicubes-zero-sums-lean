import Multicubes.AtlasInterpolation
namespace Multicubes

-- Cross multiplication avoids division at vanishing polynomial factors.
theorem common_scaled_direction_zero {r n : ℕ}
    (F G : PolyMap r n) (a b : MvPolynomial (Fin r) ℤ)
    (ha : a ≠ 0) (hG : IsZeroMap G)
    (h : ∀ i, a*F i = b*G i) : IsZeroMap F := by
  apply cancel_map_factor F a ha
  have he : (fun i => a*F i) = (fun i => b*G i) := funext h
  rw [he]
  exact scale_map_zero G b hG

end Multicubes
