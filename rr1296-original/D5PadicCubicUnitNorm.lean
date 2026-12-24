import D5NormUnitLift
namespace D5PadicCubicUnitNorm
open Polynomial D5ResidueCubic D5PadicResidue D5ActualPadicNorm D5NormUnitLift
open D5CubicResidueNorm D5NormCoeffExact D5CubicAdjActual D5NormDivisibility
variable {p:ℕ}[Fact p.Prime]

/-- Actual original cubic p-adic norm at U,V units and β unit.
    All residue factor fields use the SAME β polynomial. The resulting
    f,g are in the true original integral quotient, not separately
    selected in unrelated fields. -/
theorem padic_cubic_unit_norm (d U c Z:ℤ_[p])(V:ℤ_[p]ˣ)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hB:(PadicInt.toZMod Z)^3-PadicInt.toZMod d≠0):
    ∃ f g:AdjoinRoot (fCube d),
      AdjoinRoot.of (fCube d) (V:ℤ_[p])*f^2+AdjoinRoot.of (fCube d) U*g^2=
        AdjoinRoot.of (fCube d) c*(AdjoinRoot.of (fCube d) Z-AdjoinRoot.root (fCube d)) :=by
  let F:=fCube d
  let A:=AdjoinRoot F
  let of:=AdjoinRoot.of F
  let theta:=AdjoinRoot.root F
  let V' : Aˣ:=Units.map of.toMonoidHom V
  let B:=of (c*(V:ℤ_[p]))*(of Z-theta)
  let C0:=of (U*(V:ℤ_[p]))
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  let E:=reduceEquiv F
  let red:A→+*AdjoinRoot (F.map bar):=E.toRingHom.comp (Ideal.Quotient.mk (J F))
  have hred (x:Polynomial ℤ_[p]):red (AdjoinRoot.mk F x)=AdjoinRoot.mk (F.map bar) (x.map bar):=
    reduceEquiv_mk F x
  have hC0:red C0=AdjoinRoot.of (F.map bar) (bar U*bar (V:ℤ_[p])):=by
    change red (AdjoinRoot.mk F (C (U*(V:ℤ_[p]))))=_
    rw [hred,map_C,map_mul]
    rfl
  have hRB:red B=AdjoinRoot.mk (F.map bar) (C (bar c*bar (V:ℤ_[p]))*(C (bar Z)-X)):=by
    have HB0:B=AdjoinRoot.mk F (C (c*(V:ℤ_[p]))*(C Z-X)):=by
      simp only [B,of,theta,map_mul,map_sub,AdjoinRoot.mk_C]
      rfl
    rw [HB0,hred]
    simp [bar]
  have hV:bar (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have Hf:F.map bar=cub (bar d):=fCube_mod d
  have Hres:∃ r s:AdjoinRoot (F.map bar),r^2+red C0*s^2=red B:=by
    rw [hC0,hRB,Hf]
    exact actual_cubic_residue_norm (bar d) (bar U*bar (V:ℤ_[p])) hd (mul_ne_zero hU hV) h2 h3 _
  obtain ⟨r,s,hrs⟩:=Hres
  obtain ⟨r₀,hr₀⟩:=Ideal.Quotient.mk_surjective (E.symm r)
  obtain ⟨s₀,hs₀⟩:=Ideal.Quotient.mk_surjective (E.symm s)
  have H0:Ideal.Quotient.mk (J F) (r₀^2+C0*s₀^2)=Ideal.Quotient.mk (J F) B:=by
    apply E.injective
    change red (r₀^2+C0*s₀^2)=red B
    simp only [map_add,map_mul,map_pow]
    have hr':red r₀=r:=by change E (Ideal.Quotient.mk (J F) r₀)=_; rw [hr₀,E.apply_symm_apply]
    have hs':red s₀=s:=by change E (Ideal.Quotient.mk (J F) s₀)=_; rw [hs₀,E.apply_symm_apply]
    rw [hr',hs']
    exact hrs
  have HB:IsUnit (Ideal.Quotient.mk (J F) B):=by
    have HX:IsUnit (red B):=by
      rw [hRB,Hf,map_mul]
      apply IsUnit.mul
      · exact (isUnit_iff_ne_zero.mpr (mul_ne_zero hc hV)).map (AdjoinRoot.of (cub (bar d)))
      · have HH:N (bar d) (bar Z) (-1) 0=(bar Z)^3-bar d:=by unfold N;ring
        have HN:IsUnit (N (bar d) (bar Z) (-1) 0):=by rw [HH];exact isUnit_iff_ne_zero.mpr hB
        have Hq:=quad_unit (bar d) (bar Z) (-1) 0 HN
        have Hp:quad (bar Z) (-1) 0=C (bar Z)-X:=by simp [quad,map_neg];ring
        rw [Hp] at Hq
        exact Hq
    have HY:=HX.map E.symm.toRingHom
    change IsUnit (E.symm (E (Ideal.Quotient.mk (J F) B))) at HY
    rwa [E.symm_apply_apply] at HY
  have hm:F.Monic:=monic_X_pow_sub_C d (by decide)
  letI:=D5FiniteFreeAdic.padic_adjoinRoot_henselian F hm
  obtain ⟨w,g,hw,_,_⟩:=norm_unit_scale_lift (J F) C0 B r₀ s₀ HB (quotient_two_unit F h2) H0
  let f:=((V'⁻¹:Aˣ):A)*w
  have hwf:of (V:ℤ_[p])*f=w:=by
    change (V':A)*(((V'⁻¹:Aˣ):A)*w)=w
    rw [←mul_assoc,Units.mul_inv,one_mul]
  refine ⟨f,g,?_⟩
  apply (V'.isUnit).mul_left_cancel
  change of (V:ℤ_[p])*(of (V:ℤ_[p])*f^2+of U*g^2)=
    of (V:ℤ_[p])*(of c*(of Z-theta))
  have HH:of (V:ℤ_[p])*(of (V:ℤ_[p])*f^2+of U*g^2)=w^2+C0*g^2:=by
    unfold C0
    rw [←hwf,map_mul]
    ring
  rw [HH,hw]
  unfold B
  rw [map_mul]
  ring

#print axioms padic_cubic_unit_norm
end D5PadicCubicUnitNorm
