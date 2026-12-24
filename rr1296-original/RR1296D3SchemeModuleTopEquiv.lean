import RR1296D3SchemeModuleUnit
namespace RR1296D3SchemeModuleTopEquiv
open AlgebraicGeometry CategoryTheory Opposite Limits RR1296D3SchemeModuleUnit
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (X : Scheme.{u})
noncomputable def sectionsTopEquiv (M : X.Modules) : M.val.sections ≃ Γ(M, ⊤) where
  toFun s := s.val (op ⊤)
  invFun s := topSection X M s
  left_inv s := by
    apply Subtype.ext
    funext U
    exact s.property (homOfLE (show U.unop≤⊤ from le_top)).op
  right_inv s := by
    change M.presheaf.map (homOfLE (show (⊤ : X.Opens)≤⊤ from le_top)).op s=s
    have h : (homOfLE (show (⊤ : X.Opens)≤⊤ from le_top)).op = 𝟙 _ := Subsingleton.elim _ _
    rw [h]
    exact congrArg (fun f : Γ(M,⊤) ⟶ Γ(M,⊤) => f s) (M.presheaf.map_id (op ⊤))
noncomputable def homTopEquiv (M : X.Modules) : (O X ⟶ M) ≃ Γ(M, ⊤) :=
  M.unitHomEquiv.trans (sectionsTopEquiv X M)
theorem homTop_apply (M : X.Modules) (f : O X ⟶ M) :
  homTopEquiv X M f = f.app ⊤ (1 : Γ(X,⊤)) := rfl
theorem homTop_comp {M N : X.Modules} (f : O X ⟶ M) (g : M ⟶ N) :
  homTopEquiv X N (f ≫ g) = g.app ⊤ (homTopEquiv X M f) := rfl
#print axioms homTopEquiv
#print axioms homTop_comp
end RR1296D3SchemeModuleTopEquiv


