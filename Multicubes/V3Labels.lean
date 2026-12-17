import Multicubes.AtlasLeafControl
namespace Multicubes

-- Section vthree: five signed two-adic anchors, four three-adic
-- anchors and three orders.
def signedAnchor (i : Fin 5) : Fin 4 × ℤ :=
  ![(0,-1),(1,1),(2,1),(2,-1),(3,-1)] i

abbrev V3GenericLabel := Fin 5 × Fin 4 × Fin 3

theorem v3_generic_count : Fintype.card V3GenericLabel = 60 := by
  decide

theorem v3_total_count : Fintype.card (V3GenericLabel ⊕ Fin 15) = 75 := by
  decide

theorem v3_input_count : 364 - 33 + 11 + 149 - 1 = (490 : ℕ) := by
  decide

theorem v3_six_input_count : 937 - 6*(48+5) = (619 : ℕ) := by
  decide

theorem v3_seven_input_count : 411 - 2*(48+2) = (311 : ℕ) := by
  decide

end Multicubes
