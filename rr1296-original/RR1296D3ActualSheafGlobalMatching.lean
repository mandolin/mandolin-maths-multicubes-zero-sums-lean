import RR1296D3ActualTwistedSectionHom
import RR1296D3ActualTwistedTopMaps
import RR1296D3SchemeModuleTopEquiv
namespace RR1296D3ActualSheafGlobalMatching
open AlgebraicGeometry CategoryTheory Opposite Limits RR1296D3SchemeModuleUnit RR1296D3SchemeModuleRestriction
open RR1296D3ActualChartGlobalTwist RR1296D3ActualGlobalGlueLegs RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf
open RR1296D3ActualTwistedSectionHom RR1296D3ActualTwistedTopMaps RR1296D3SchemeModuleTopEquiv
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
noncomputable def homMatchingTopEquiv (n:Nat) :
    homMatching K n (O (actualCurve K)) ≃
    {pq : Γ(finiteScheme K,⊤) × Γ(infinityScheme K,⊤) // actualGlobalMatching K n pq} where
  toFun pq := ⟨(homTopEquiv (actualCurve K) (fPush K) pq.val.1,
    homTopEquiv (actualCurve K) (iPush K) pq.val.2), by
      have H := congrArg (homTopEquiv (actualCurve K) (oPush K)) pq.property
      simp only [←Category.assoc,homTop_comp,fRes_top,iRes_top,twist_top] at H
      exact H⟩
  invFun pq := ⟨((homTopEquiv (actualCurve K) (fPush K)).symm pq.val.1,
    (homTopEquiv (actualCurve K) (iPush K)).symm pq.val.2),by
      apply (homTopEquiv (actualCurve K) (oPush K)).injective
      simp only [←Category.assoc,homTop_comp,Equiv.apply_symm_apply,fRes_top,iRes_top,twist_top]
      exact pq.property⟩
  left_inv pq := by
    apply Subtype.ext
    exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
  right_inv pq := by
    apply Subtype.ext
    exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
noncomputable def actualSheafGlobalEquiv (n:Nat) :
    Γ(actualTwistedSheaf K n,⊤) ≃
    {pq : Γ(finiteScheme K,⊤) × Γ(infinityScheme K,⊤) // actualGlobalMatching K n pq} :=
    (homTopEquiv (actualCurve K) (actualTwistedSheaf K n)).symm.trans
      ((sectionHomEquiv K n (O (actualCurve K))).trans (homMatchingTopEquiv K n))
noncomputable def actualSheafPoleEquiv [IsAlgClosed K] (n:Nat) (hn:4≤n) :
    Γ(actualTwistedSheaf K n,⊤) ≃
    {p : RR1296D3ActualAffineNormalForm.ActualAffine K // RR1296D3ActualAffinePoleSpace.poleBound n p} :=
    (actualSheafGlobalEquiv K n).trans (actualGlobalMatchingPoleEquiv K n hn).symm
#print axioms actualSheafGlobalEquiv
#print axioms actualSheafPoleEquiv
end RR1296D3ActualSheafGlobalMatching

