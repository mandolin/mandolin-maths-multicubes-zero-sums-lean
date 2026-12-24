import RR1296D3ActualCurveOverlapExact
namespace RR1296D3ActualLocalRestrictionIso
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3SchemeModuleRestriction RR1296D3SchemeModuleUnit
open RR1296D3ActualTwistedSheaf RR1296D3ActualChartGlobalTwist RR1296D3ActualCurveOverlapExact
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
theorem iPreimage_subset (U : (RR1296D3RealSchemeGlue.actualCurve K).Opens)
    (h : U≤(fChart K).opensRange) : (iChart K) ⁻¹ᵁ U ≤ (overlapInfinityLeg K).opensRange := by
  intro v hv
  obtain ⟨a,ha⟩ := h hv
  have H : iChart K v ∈ Set.range (oChart K) := by
    rw [overlap_range_exact]
    exact ⟨⟨a,ha⟩,⟨v,rfl⟩⟩
  obtain ⟨w,hw⟩ := H
  refine ⟨w,(iChart K).isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun f : overlapScheme K ⟶ RR1296D3RealSchemeGlue.actualCurve K => f w) (oChart_eq K)).trans hw
theorem fPreimage_subset (U : (RR1296D3RealSchemeGlue.actualCurve K).Opens)
    (h : U≤(iChart K).opensRange) : (fChart K) ⁻¹ᵁ U ≤ (overlapFiniteLeg K).opensRange := by
  intro v hv
  obtain ⟨b,hb⟩ := h hv
  have H : fChart K v ∈ Set.range (oChart K) := by
    rw [overlap_range_exact]
    exact ⟨⟨v,rfl⟩,⟨b,hb⟩⟩
  obtain ⟨w,hw⟩ := H
  exact ⟨w,(fChart K).isOpenEmbedding.injective hw⟩
variable {X Y : Scheme.{u}}
theorem restriction_app_iso (f : X ⟶ Y) [IsOpenImmersion f] (U:Y.Opens) (h:U≤f.opensRange) :
    IsIso ((restriction f).app U) := by
  have E : (restriction f).app U = (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab).map (f.app U) := by
    ext v
    let v0 : Γ(Y,U) := v
    exact restriction_app f U v0
  rw [E]
  letI := f.isIso_app U h
  infer_instance
theorem fRes_app_iso (U : (RR1296D3RealSchemeGlue.actualCurve K).Opens)
    (h : U≤(iChart K).opensRange) : IsIso ((fRes K).app U) := by
  rw [fRes,Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforwardComp_hom_app_app]
  change IsIso ((restriction (overlapFiniteLeg K)).app ((fChart K) ⁻¹ᵁ U) ≫ 𝟙 _)
  rw [Category.comp_id]
  exact restriction_app_iso _ _ (fPreimage_subset K U h)
theorem iRes_app_iso (U : (RR1296D3RealSchemeGlue.actualCurve K).Opens)
    (h : U≤(fChart K).opensRange) : IsIso ((iRes K).app U) := by
  haveI H1 : IsIso (((Scheme.Modules.pushforward (iChart K)).map (restriction (overlapInfinityLeg K))).app U) := by
    change IsIso ((restriction (overlapInfinityLeg K)).app ((iChart K) ⁻¹ᵁ U))
    exact restriction_app_iso _ _ (iPreimage_subset K U h)
  haveI H2 : IsIso (((Scheme.Modules.pushforwardComp (overlapInfinityLeg K) (iChart K)).hom.app (O (overlapScheme K))).app U) :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso ((Scheme.Modules.pushforwardComp (overlapInfinityLeg K) (iChart K)).hom.app (O (overlapScheme K))))) U
  haveI H3 : IsIso (((Scheme.Modules.pushforwardCongr (oChart_eq K)).hom.app (O (overlapScheme K))).app U) :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso ((Scheme.Modules.pushforwardCongr (oChart_eq K)).hom.app (O (overlapScheme K))))) U
  rw [iRes,Scheme.Modules.Hom.comp_app,Scheme.Modules.Hom.comp_app]
  infer_instance
#print axioms fRes_app_iso
#print axioms iRes_app_iso
end RR1296D3ActualLocalRestrictionIso


