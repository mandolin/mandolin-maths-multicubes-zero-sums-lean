import RR1296D3ActualTwistedSheaf
namespace RR1296D3ActualTwistedSectionHom
open AlgebraicGeometry CategoryTheory Opposite Limits RR1296D3SchemeModuleUnit RR1296D3SchemeModuleRestriction
open RR1296D3ActualChartGlobalTwist RR1296D3ActualGlobalGlueLegs RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
noncomputable def homMatching (n:Nat) (V:(actualCurve K).Modules) :=
 {pq : (V ⟶ fPush K) × (V ⟶ iPush K) // pq.1 ≫ fRes K ≫ (twistIso K n).hom = pq.2 ≫ iRes K}
noncomputable def sectionHomEquiv (n:Nat) (V:(actualCurve K).Modules) :
 (V ⟶ actualTwistedSheaf K n) ≃ homMatching K n V where
 toFun f := ⟨(f ≫ finiteProjection K n,f ≫ infinityProjection K n),by
   simp only [Category.assoc,actualTwistedSheaf_matching]⟩
 invFun pq := kernel.lift _ (prod.lift pq.val.1 pq.val.2) (by
   rw [twistDifference,Preadditive.comp_sub,sub_eq_zero]
   simp only [Category.assoc,prod.lift_fst_assoc,prod.lift_snd_assoc]
   exact pq.property)
 left_inv f := by
   apply (cancel_mono (kernel.ι (twistDifference K n))).mp
   simp only [kernel.lift_ι]
   apply prod.hom_ext
   · simp [finiteProjection]
   · simp [infinityProjection]
 right_inv pq := by
   apply Subtype.ext
   apply Prod.ext
   · simp [finiteProjection]
   · simp [infinityProjection]
#print axioms sectionHomEquiv
end RR1296D3ActualTwistedSectionHom

