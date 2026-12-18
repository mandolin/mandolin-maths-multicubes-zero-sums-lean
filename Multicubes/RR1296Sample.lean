import Mathlib
namespace Multicubes
abbrev RRField := ZMod 100049
def rrPoints : Fin 4 → RRField × RRField :=
  ![(17361,55426),(18572,36591),(16047,33476),(32783,848)]
theorem rr_sample_u : (42704 : RRField)^3 = 2 := by decide
theorem rr_sample_i : (17682 : RRField)^2 = -1 := by decide
theorem rr_sample_curve : ∀ j : Fin 4,
    4*(rrPoints j).2^3 = (rrPoints j).1^6-1 := by decide
end Multicubes
