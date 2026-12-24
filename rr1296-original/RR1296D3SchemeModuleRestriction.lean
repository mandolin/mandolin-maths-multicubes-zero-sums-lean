import RR1296D3SchemeModuleUnit
namespace RR1296D3SchemeModuleRestriction
open AlgebraicGeometry CategoryTheory Opposite Limits RR1296D3SchemeModuleUnit
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
noncomputable def restriction (f : X ⟶ Y) : O Y ⟶ (Scheme.Modules.pushforward f).obj (O X) :=
  ((Scheme.Modules.pushforward f).obj (O X)).unitHomEquiv.symm
    (topSection Y _ (show Γ(X,f ⁻¹ᵁ ⊤) from 1))
theorem restriction_app (f : X ⟶ Y) (U : Y.Opens) (v : Γ(Y,U)) :
    (restriction f).app U v=f.app U v := by
  change f.app U v * X.presheaf.map ((TopologicalSpace.Opens.map f.base).map (homOfLE (show U≤⊤ from le_top))).op 1=f.app U v
  let r := X.presheaf.map ((TopologicalSpace.Opens.map f.base).map (homOfLE (show U≤⊤ from le_top))).op
  change f.app U v * r.hom 1 = f.app U v
  rw [map_one,mul_one]
#print axioms restriction_app
end RR1296D3SchemeModuleRestriction

