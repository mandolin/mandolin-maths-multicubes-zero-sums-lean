import Multicubes.AtlasPolynomial
namespace Multicubes
namespace RingAtlas
variable {R : Type*} [CommRing R]

-- Weighted homogeneous gate; unlike linear selection, preserves the equation
-- for every control value, provided the input is valid.
def gate (c : R) (a : RingAtlas R) : RingAtlas R :=
  ⟨a.modulus, c*a.h, c*a.s, c^2*a.z, c^6*a.q⟩

theorem gate_defect (c : R) (a : RingAtlas R) :
    (gate c a).defect = c^6*a.defect := by
  simp only [gate, defect]
  ring

theorem gate_valid (c : R) (a : RingAtlas R) (h : a.defect = 0) :
    (gate c a).defect = 0 := by
  rw [gate_defect, h, mul_zero]

theorem gate_one (a : RingAtlas R) : gate 1 a = a := by
  cases a
  simp [gate]

theorem gate_zero (a : RingAtlas R) :
    gate 0 a = ⟨a.modulus,0,0,0,0⟩ := by
  simp [gate]

end RingAtlas
end Multicubes
