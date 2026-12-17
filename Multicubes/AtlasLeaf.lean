import Multicubes.AtlasGate
namespace Multicubes
namespace RingAtlas
variable {R : Type*} [CommRing R]

-- A polynomial leaf, with its neutral specialization at the zero input.
def neutralLeaf (c : R) : RingAtlas R := ⟨1, c, c, 0, 0⟩

theorem neutralLeaf_valid (c : R) : (neutralLeaf c).defect = 0 := by
  simp [neutralLeaf, defect]

theorem neutralLeaf_zero : neutralLeaf (0 : R) = unit := by
  rfl

-- A leaf with H=S and Z=n*w; its quotient is polynomial.
def diagonalLeaf (n h w : R) : RingAtlas R :=
  ⟨n,h,h,n*w,4*n^2*w^3⟩

theorem diagonalLeaf_valid (n h w : R) :
    (diagonalLeaf n h w).defect = 0 := by
  simp only [diagonalLeaf, defect]
  ring

theorem diagonalLeaf_neutral : diagonalLeaf (1 : R) 0 0 = unit := by
  simp [diagonalLeaf, unit]

end RingAtlas
end Multicubes
