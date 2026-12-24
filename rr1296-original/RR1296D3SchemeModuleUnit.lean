import RR1296D3ActualGlobalGlueLegs
import Mathlib.AlgebraicGeometry.Modules.Sheaf
namespace RR1296D3SchemeModuleUnit
open AlgebraicGeometry CategoryTheory Opposite Limits
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (X : Scheme.{u})
noncomputable def O : X.Modules := SheafOfModules.unit X.ringCatSheaf
noncomputable def topSection (M : X.Modules) (s : Γ(M, ⊤)) : M.val.sections :=
  PresheafOfModules.sectionsMk (fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
    intro U V f
    rw [←PresheafOfModules.map_comp_apply]
    congr 1)
noncomputable def multiplication (s : Γ(X, ⊤)) : O X ⟶ O X :=
  (O X).unitHomEquiv.symm (topSection X (O X) s)
theorem multiplication_app (s : Γ(X, ⊤)) (U:X.Opens) (v : Γ(X,U)) :
    (multiplication X s).app U v = v * X.presheaf.map (homOfLE le_top).op s := by
  rfl
theorem multiplication_comp (s t : Γ(X,⊤)) :
    multiplication X s ≫ multiplication X t = multiplication X (s*t) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext v
  let v0 : Γ(X,U) := v
  change (v0 * X.presheaf.map (homOfLE (show U≤⊤ from le_top)).op s) * X.presheaf.map (homOfLE (show U≤⊤ from le_top)).op t = v0 * X.presheaf.map (homOfLE (show U≤⊤ from le_top)).op (s*t)
  rw [map_mul]
  ring
theorem multiplication_one : multiplication X 1 = 𝟙 (O X) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext v
  let v0 : Γ(X,U) := v
  change v0 * X.presheaf.map (homOfLE (show U≤⊤ from le_top)).op 1 = v0
  simp
noncomputable def multiplicationIso (s : Γ(X,⊤)ˣ) : O X ≅ O X where
  hom := multiplication X s.val
  inv := multiplication X s.inv
  hom_inv_id := by rw [multiplication_comp,s.val_inv,multiplication_one]
  inv_hom_id := by rw [multiplication_comp,s.inv_val,multiplication_one]
#print axioms multiplicationIso
end RR1296D3SchemeModuleUnit



