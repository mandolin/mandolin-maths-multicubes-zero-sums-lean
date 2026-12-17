import Multicubes.AtlasLeaf
namespace Multicubes
namespace RingAtlas
variable {R : Type*} [CommRing R]

-- Gate the inputs of a leaf, not its output coordinates.
def controlledDiagonal (c n h w : R) : RingAtlas R :=
  diagonalLeaf (1+c*(n-1)) (c*h) (c*w)

theorem controlledDiagonal_valid (c n h w : R) :
    (controlledDiagonal c n h w).defect = 0 :=
  diagonalLeaf_valid _ _ _

theorem controlledDiagonal_zero (n h w : R) :
    controlledDiagonal 0 n h w = unit := by
  simp [controlledDiagonal, diagonalLeaf_neutral]

theorem controlledDiagonal_one (n h w : R) :
    controlledDiagonal 1 n h w = diagonalLeaf n h w := by
  have hn : 1+1*(n-1) = n := by ring
  simp [controlledDiagonal, hn]

end RingAtlas
end Multicubes
