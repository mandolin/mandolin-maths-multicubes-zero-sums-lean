import RR1296D3ActualCurveBaseField
import RR1296D3ActualSheafGlobalMatching
import RR1296D3ActualMatchingLocalLinear
namespace RR1296D3ActualSheafGlobalLinear
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualOverlap
open RR1296D3RealSchemeGlue RR1296D3ActualChartGlobalTwist RR1296D3ActualTwistedSheaf
open RR1296D3ActualSheafGlobalMatching RR1296D3ActualMatchingLocalLinear RR1296D3ActualCurveBaseField
open RR1296D3ActualTwistedSectionHom RR1296D3SchemeModuleTopEquiv
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
noncomputable instance sectionModule (n:Nat) : Module K Γ(actualTwistedSheaf K n,⊤) :=
 Module.compHom _ (curveConstants K)
theorem globalEquiv_fst (n:Nat) (s : Γ(actualTwistedSheaf K n,⊤)) :
    (actualSheafGlobalEquiv K n s).val.1=(finiteProjection K n).app ⊤ s := by
  change homTopEquiv (actualCurve K) (fPush K)
    ((homTopEquiv (actualCurve K) (actualTwistedSheaf K n)).symm s ≫ finiteProjection K n)=_
  rw [homTop_comp,Equiv.apply_symm_apply]
theorem globalEquiv_snd (n:Nat) (s : Γ(actualTwistedSheaf K n,⊤)) :
    (actualSheafGlobalEquiv K n s).val.2=(infinityProjection K n).app ⊤ s := by
  change homTopEquiv (actualCurve K) (iPush K)
    ((homTopEquiv (actualCurve K) (actualTwistedSheaf K n)).symm s ≫ infinityProjection K n)=_
  rw [homTop_comp,Equiv.apply_symm_apply]
noncomputable def actualSheafMatchingEquiv (n:Nat) :
    Γ(actualTwistedSheaf K n,⊤) ≃ matchingSubmodule (K:=K) n :=
  (actualSheafGlobalEquiv K n).trans ((actualGlobalMatchingEquiv K n).trans
    (Equiv.subtypeEquivRight (fun p => (mem_matching_iff n p).symm)))
theorem globalLinear_fst (n:Nat) (s : Γ(actualTwistedSheaf K n,⊤)) :
    (actualSheafMatchingEquiv K n s).val.1=finiteGlobalEquiv K ((finiteProjection K n).app ⊤ s) := by
  change finiteGlobalEquiv K (actualSheafGlobalEquiv K n s).val.1=_
  rw [globalEquiv_fst]
theorem globalLinear_snd (n:Nat) (s : Γ(actualTwistedSheaf K n,⊤)) :
    (actualSheafMatchingEquiv K n s).val.2=infinityGlobalEquiv K ((infinityProjection K n).app ⊤ s) := by
  change infinityGlobalEquiv K (actualSheafGlobalEquiv K n s).val.2=_
  rw [globalEquiv_snd]
noncomputable def actualSheafGlobalLinear (n:Nat) :
    Γ(actualTwistedSheaf K n,⊤) ≃ₗ[K] matchingSubmodule (K:=K) n where
  toEquiv := actualSheafMatchingEquiv K n
  map_add' s t := by
    apply Subtype.ext
    apply Prod.ext
    · change (actualSheafMatchingEquiv K n (s+t)).val.1=(actualSheafMatchingEquiv K n s).val.1+(actualSheafMatchingEquiv K n t).val.1
      simp only [globalLinear_fst,map_add]
    · change (actualSheafMatchingEquiv K n (s+t)).val.2=(actualSheafMatchingEquiv K n s).val.2+(actualSheafMatchingEquiv K n t).val.2
      simp only [globalLinear_snd,map_add]
  map_smul' c s := by
    apply Subtype.ext
    apply Prod.ext
    · change (actualSheafMatchingEquiv K n (c • s)).val.1=c • (actualSheafMatchingEquiv K n s).val.1
      rw [globalLinear_fst,globalLinear_fst]
      change finiteGlobalEquiv K ((finiteProjection K n).app ⊤ (curveConstants K c • s))=_
      rw [Scheme.Modules.Hom.app_smul]
      let v : Γ(finiteScheme K,⊤) := (finiteProjection K n).app ⊤ s
      change finiteGlobalEquiv K ((fChart K).appTop (curveConstants K c) * v)=_
      rw [map_mul,finiteConstants,Algebra.smul_def]
    · change (actualSheafMatchingEquiv K n (c • s)).val.2=c • (actualSheafMatchingEquiv K n s).val.2
      rw [globalLinear_snd,globalLinear_snd]
      change infinityGlobalEquiv K ((infinityProjection K n).app ⊤ (curveConstants K c • s))=_
      rw [Scheme.Modules.Hom.app_smul]
      let v : Γ(infinityScheme K,⊤) := (infinityProjection K n).app ⊤ s
      change infinityGlobalEquiv K ((iChart K).appTop (curveConstants K c) * v)=_
      rw [map_mul,infinityConstants,Algebra.smul_def]
#print axioms actualSheafGlobalLinear
end RR1296D3ActualSheafGlobalLinear


