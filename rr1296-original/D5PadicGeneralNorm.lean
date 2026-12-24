import D5GeneralResidueNorm
import D5NormUnitLift
import D5PadicSplitUnits
namespace D5PadicGeneralNorm
open Polynomial D5GeneralResidueNorm D5PadicResidue D5NormUnitLift D5ActualPadicNorm
variable {p:ℕ}[Fact p.Prime]

/-- Actual integral monic algebra norm lift at any separable residue,
    from a single target polynomial and one true residue unit. -/
theorem padic_monic_unit_norm (F B:Polynomial ℤ_[p])(A:ℤ_[p])
    (hm:F.Monic)(hs:(F.map PadicInt.toZMod).Separable)
    (hA:PadicInt.toZMod A≠0)(h2:(2:ZMod p)≠0)
    (hB:IsUnit (AdjoinRoot.mk (F.map PadicInt.toZMod) (B.map PadicInt.toZMod))):
    ∃ r s:AdjoinRoot F,r^2+AdjoinRoot.of F A*s^2=AdjoinRoot.mk F B:=by
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  let C0:=AdjoinRoot.of F A
  let B0:=AdjoinRoot.mk F B
  let E:=reduceEquiv F
  let red:AdjoinRoot F→+*AdjoinRoot (F.map bar):=E.toRingHom.comp (Ideal.Quotient.mk (J F))
  have hred (x:Polynomial ℤ_[p]):red (AdjoinRoot.mk F x)=AdjoinRoot.mk (F.map bar) (x.map bar):=reduceEquiv_mk F x
  have hC:red C0=AdjoinRoot.of (F.map bar) (bar A):=by
    change red (AdjoinRoot.mk F (C A))=_
    rw [hred,map_C]
    rfl
  have Hres:∃ r s:AdjoinRoot (F.map bar),r^2+red C0*s^2=red B0:=by
    rw [hC]
    change ∃ r s, r^2+AdjoinRoot.of (F.map bar) (bar A)*s^2=red (AdjoinRoot.mk F B)
    rw [hred]
    exact actual_poly_residue_norm (F.map bar) (bar A) (hm.map _) hs hA h2 _
  obtain ⟨r,s,hrs⟩:=Hres
  obtain ⟨r₀,hr₀⟩:=Ideal.Quotient.mk_surjective (E.symm r)
  obtain ⟨s₀,hs₀⟩:=Ideal.Quotient.mk_surjective (E.symm s)
  have H0:Ideal.Quotient.mk (J F) (r₀^2+C0*s₀^2)=Ideal.Quotient.mk (J F) B0:=by
    apply E.injective
    change red (r₀^2+C0*s₀^2)=red B0
    simp only [map_add,map_mul,map_pow]
    have hr':red r₀=r:=by change E (Ideal.Quotient.mk (J F) r₀)=_;rw [hr₀,E.apply_symm_apply]
    have hs':red s₀=s:=by change E (Ideal.Quotient.mk (J F) s₀)=_;rw [hs₀,E.apply_symm_apply]
    rw [hr',hs']
    exact hrs
  have HB:IsUnit (Ideal.Quotient.mk (J F) B0):=by
    have HX:IsUnit (red B0):=by change IsUnit (red (AdjoinRoot.mk F B));rw [hred];exact hB
    have HY:=HX.map E.symm.toRingHom
    change IsUnit (E.symm (E (Ideal.Quotient.mk (J F) B0))) at HY
    rwa [E.symm_apply_apply] at HY
  letI:=D5FiniteFreeAdic.padic_adjoinRoot_henselian F hm
  obtain ⟨w,g,hw,_,_⟩:=norm_unit_scale_lift (J F) C0 B0 r₀ s₀ HB (quotient_two_unit F h2) H0
  exact ⟨w,g,hw⟩

/-- Scalar norm of any true p-adic unit with coefficient a having
    nonzero residue, via the same finite residue norm and Hensel lift. -/
theorem padic_scalar_unit_norm (A B:ℤ_[p])(hA:PadicInt.toZMod A≠0)(hB:IsUnit B)(h2:(2:ZMod p)≠0):
    ∃ r s:ℤ_[p],r^2+A*s^2=B:=by
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  let E:=resE (p:=p)
  have HB:IsUnit (Ideal.Quotient.mk I B):=hB.map (Ideal.Quotient.mk I)
  have H2:IsUnit (Ideal.Quotient.mk I (2:ℤ_[p])):=
    (D5PadicSplitUnits.unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)).map (Ideal.Quotient.mk I)
  obtain ⟨r,s,hrs⟩:=D5FiniteQuadNorm.finite_quad_norm (PadicInt.toZMod A) (PadicInt.toZMod B) hA h2
  obtain ⟨r₀,hr₀⟩:=ZMod.ringHom_surjective PadicInt.toZMod r
  obtain ⟨s₀,hs₀⟩:=ZMod.ringHom_surjective PadicInt.toZMod s
  have H0:Ideal.Quotient.mk I (r₀^2+A*s₀^2)=Ideal.Quotient.mk I B:=by
    apply E.injective
    simp only [map_pow,map_add,map_mul]
    change PadicInt.toZMod r₀^2+PadicInt.toZMod A*PadicInt.toZMod s₀^2=PadicInt.toZMod B
    rw [hr₀,hs₀]
    exact hrs
  obtain ⟨u,v,H,_,_⟩:=norm_unit_scale_lift I A B r₀ s₀ HB H2 H0
  exact ⟨u,v,H⟩

#print axioms padic_monic_unit_norm
#print axioms padic_scalar_unit_norm
end D5PadicGeneralNorm
