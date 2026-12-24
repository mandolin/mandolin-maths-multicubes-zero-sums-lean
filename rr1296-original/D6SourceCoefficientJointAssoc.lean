import D6SourceCoefficientAtlasLiteral
namespace D6ActualAtlasJoin
variable {R : Type} [CommRing R]
theorem joint_assoc_all (x y z : Quad R) : joint (joint x y) z = joint x (joint y z) := by
  cases x; cases y; cases z
  simp only [joint, Quad.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring
theorem joint_comm_all (x y : Quad R) : joint x y = joint y x := by
  cases x; cases y
  simp only [joint,Quad.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring
#print axioms joint_assoc_all
#print axioms joint_comm_all
end D6ActualAtlasJoin

