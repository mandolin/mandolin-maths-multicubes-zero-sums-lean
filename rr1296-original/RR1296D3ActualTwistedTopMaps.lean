import RR1296D3ActualTwistedSheaf
namespace RR1296D3ActualTwistedTopMaps
open AlgebraicGeometry CategoryTheory Opposite Limits RR1296D3SchemeModuleUnit RR1296D3SchemeModuleRestriction
open RR1296D3ActualChartGlobalTwist RR1296D3ActualGlobalGlueLegs RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
theorem fRes_top (p : Γ(finiteScheme K,⊤)) :
  (fRes K).app ⊤ p=(overlapFiniteLeg K).appTop p := by
  change (fRes K).app ⊤ p=_
  rw [fRes,Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforwardComp_hom_app_app]
  change (restriction (overlapFiniteLeg K)).app ⊤ p=_
  exact restriction_app _ _ _
theorem iRes_top (q : Γ(infinityScheme K,⊤)) :
  (iRes K).app ⊤ q=(overlapInfinityLeg K).appTop q := by
  rw [iRes,Scheme.Modules.Hom.comp_app,Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app,Scheme.Modules.pushforwardCongr_hom_app_app]
  change (O (overlapScheme K)).presheaf.map (eqToHom _).op ((restriction (overlapInfinityLeg K)).app ⊤ q)=_
  have h : (eqToHom (show (⊤ : (overlapScheme K).Opens) = ⊤ from rfl)).op=𝟙 _ := Subsingleton.elim _ _
  rw [h]
  let O0 := O (overlapScheme K)
  let v : Γ(O0,⊤) := (restriction (overlapInfinityLeg K)).app ⊤ q
  change O0.presheaf.map (𝟙 (op ⊤)) v = _
  have H := congrArg (fun f : Γ(O0,⊤) ⟶ Γ(O0,⊤) => f v) (O0.presheaf.map_id (op ⊤))
  exact H.trans (restriction_app _ _ _)
theorem twist_top (n : Nat) (v : Γ(overlapScheme K,⊤)) :
  ((twistIso K n).hom).app ⊤ v=(actualGlobalTwistUnit K n : Γ(overlapScheme K,⊤))*v := by
  let X := overlapScheme K
  change (multiplication X (actualGlobalTwistUnit K n : Γ(X,⊤))).app ⊤ v=_
  rw [multiplication_app]
  have h : (homOfLE (show (⊤ : X.Opens)≤⊤ from le_top)).op = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  let s : Γ(X,⊤) := actualGlobalTwistUnit K n
  change v * X.presheaf.map (𝟙 (op ⊤)) s = s*v
  have H := congrArg (fun f : Γ(X,⊤) ⟶ Γ(X,⊤) => f s) (X.presheaf.map_id (op ⊤))
  calc
    _ = v*s := congrArg (v*·) H
    _ = _ := mul_comm _ _
#print axioms fRes_top
#print axioms iRes_top
#print axioms twist_top
end RR1296D3ActualTwistedTopMaps

