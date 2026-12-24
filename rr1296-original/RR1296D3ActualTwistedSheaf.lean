import RR1296D3SchemeModuleRestriction
namespace RR1296D3ActualTwistedSheaf
open AlgebraicGeometry CategoryTheory Opposite Limits RR1296D3SchemeModuleUnit RR1296D3SchemeModuleRestriction
open RR1296D3ActualChartGlobalTwist RR1296D3ActualGlobalGlueLegs RR1296D3RealSchemeGlue
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
noncomputable def fChart : finiteScheme K ⟶ actualCurve K := actualCurveChart K false
noncomputable def iChart : infinityScheme K ⟶ actualCurve K := actualCurveChart K true
noncomputable def oChart : overlapScheme K ⟶ actualCurve K := overlapFiniteLeg K ≫ fChart K
theorem oChart_eq : overlapInfinityLeg K ≫ iChart K = oChart K := (actual_overlap_glue K).symm
noncomputable def fPush : (actualCurve K).Modules := (Scheme.Modules.pushforward (fChart K)).obj (O (finiteScheme K))
noncomputable def iPush : (actualCurve K).Modules := (Scheme.Modules.pushforward (iChart K)).obj (O (infinityScheme K))
noncomputable def oPush : (actualCurve K).Modules := (Scheme.Modules.pushforward (oChart K)).obj (O (overlapScheme K))
noncomputable def fRes : fPush K ⟶ oPush K :=
  (Scheme.Modules.pushforward (fChart K)).map (restriction (overlapFiniteLeg K)) ≫
    (Scheme.Modules.pushforwardComp (overlapFiniteLeg K) (fChart K)).hom.app (O (overlapScheme K))
noncomputable def iRes : iPush K ⟶ oPush K :=
  (Scheme.Modules.pushforward (iChart K)).map (restriction (overlapInfinityLeg K)) ≫
    (Scheme.Modules.pushforwardComp (overlapInfinityLeg K) (iChart K)).hom.app (O (overlapScheme K)) ≫
      (Scheme.Modules.pushforwardCongr (oChart_eq K)).hom.app (O (overlapScheme K))
noncomputable def twistIso (n : Nat) : oPush K ≅ oPush K :=
  (Scheme.Modules.pushforward (oChart K)).mapIso (multiplicationIso (overlapScheme K) (actualGlobalTwistUnit K n))
noncomputable def twistDifference (n:Nat) : fPush K ⨯ iPush K ⟶ oPush K :=
  prod.fst ≫ fRes K ≫ (twistIso K n).hom - prod.snd ≫ iRes K
noncomputable def actualTwistedSheaf (n : Nat) : (actualCurve K).Modules :=
  kernel (twistDifference K n)
noncomputable def finiteProjection (n : Nat) : actualTwistedSheaf K n ⟶ fPush K :=
  kernel.ι (twistDifference K n) ≫ prod.fst
noncomputable def infinityProjection (n : Nat) : actualTwistedSheaf K n ⟶ iPush K :=
  kernel.ι (twistDifference K n) ≫ prod.snd
theorem actualTwistedSheaf_matching (n:Nat) :
    finiteProjection K n ≫ fRes K ≫ (twistIso K n).hom = infinityProjection K n ≫ iRes K := by
  have h := kernel.condition (twistDifference K n)
  rw [twistDifference, Preadditive.comp_sub, sub_eq_zero] at h
  simpa [finiteProjection,infinityProjection,Category.assoc,actualTwistedSheaf,twistDifference] using h
#print axioms actualTwistedSheaf
#print axioms actualTwistedSheaf_matching
end RR1296D3ActualTwistedSheaf

