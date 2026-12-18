import Mathlib
namespace Multicubes
abbrev RRField := ZMod 100049
def rrPoints : Fin 4 → RRField × RRField :=
  ![(17361,55426),(18572,36591),(16047,33476),(32783,848)]
theorem rr_sample_u : (42704 : RRField)^3 = 2 := by decide
theorem rr_sample_i : (17682 : RRField)^2 = -1 := by decide
-- R0 consists of points on four elliptic models, not on Gamma.
theorem rr_sample_elliptic : ∀ j : Fin 4,
    let k : RRField := if j.val < 3 then 4 else 1
    (k*(rrPoints j).2)^2 = (k*(rrPoints j).1)^3 +
      (if j.val < 3 then 16 else 4) := by decide
end Multicubes
