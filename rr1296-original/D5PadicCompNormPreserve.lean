import D5QuadCompCoeffs
import D5PadicGeneralNorm
namespace D5PadicCompNormPreserve
set_option maxHeartbeats 1000000
open Polynomial D5CubicLinearSplit D5CubicComplement D5QuadCompCoeffs
open D5PadicResidue D5NormUnitLift D5ActualPadicNorm
variable {p:ℕ}[Fact p.Prime]

/-- Lift an explicitly selected complement norm pair, preserving all four
    residue coefficients and solving exactly for the same beta. -/
theorem preserve (α A C0 Z:ℤ_[p])(r₀ a₀ s₀ b₀:ZMod p)
    (hα:PadicInt.toZMod α≠0)(h3:(3:ZMod p)≠0)(h2:(2:ZMod p)≠0)
    (hZ:PadicInt.toZMod Z=PadicInt.toZMod α)(hC:PadicInt.toZMod C0≠0)
    (h0:r₀^2-(PadicInt.toZMod α)^2*a₀^2+PadicInt.toZMod A*(s₀^2-(PadicInt.toZMod α)^2*b₀^2)=PadicInt.toZMod C0*PadicInt.toZMod Z)
    (h1:2*r₀*a₀-PadicInt.toZMod α*a₀^2+PadicInt.toZMod A*(2*s₀*b₀-PadicInt.toZMod α*b₀^2)= -PadicInt.toZMod C0):
    ∃ r a s b:ℤ_[p], r^2-α^2*a^2+A*(s^2-α^2*b^2)=C0*Z ∧
      2*r*a-α*a^2+A*(2*s*b-α*b^2)= -C0 ∧
      PadicInt.toZMod r=r₀ ∧ PadicInt.toZMod a=a₀ ∧
      PadicInt.toZMod s=s₀ ∧ PadicInt.toZMod b=b₀:=by
  let F:=compQ α
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  let F0:=compQ (bar α)
  have HF:F.map bar=F0:=by simp [F,F0,compQ,map_pow,Polynomial.map_add,Polynomial.map_mul]
  let E:=reduceEquiv F
  let red:AdjoinRoot F→+*AdjoinRoot (F.map bar):=E.toRingHom.comp (Ideal.Quotient.mk (J F))
  have hred (x:Polynomial ℤ_[p]):red (AdjoinRoot.mk F x)=AdjoinRoot.mk (F.map bar) (x.map bar):=reduceEquiv_mk F x
  let B:=AdjoinRoot.mk F (C C0*(C Z-X))
  let AC:=AdjoinRoot.of F A
  obtain ⟨r0,hr0⟩:=ZMod.ringHom_surjective bar r₀
  obtain ⟨a0,ha0⟩:=ZMod.ringHom_surjective bar a₀
  obtain ⟨s0,hs0⟩:=ZMod.ringHom_surjective bar s₀
  obtain ⟨b0,hb0⟩:=ZMod.ringHom_surjective bar b₀
  let R0:=AdjoinRoot.mk F (linP r0 a0)
  let S0:=AdjoinRoot.mk F (linP s0 b0)
  have Hβ:IsUnit (red B):=by
    change IsUnit (red (AdjoinRoot.mk F (C C0*(C Z-X))))
    rw [hred,Polynomial.map_mul,Polynomial.map_sub,map_C,map_C,map_X,HF,map_mul]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr hC).map ((AdjoinRoot.mk F0).comp C)
    · rw [map_sub]
      change IsUnit (AdjoinRoot.of F0 (bar Z)-AdjoinRoot.root F0)
      apply complement_linear_unit
      apply isUnit_iff_ne_zero.mpr
      rw [hZ]
      have HH:(bar α)^2+bar α*bar α+(bar α)^2=3*(bar α)^2:=by ring
      rw [HH]
      exact mul_ne_zero h3 (pow_ne_zero _ hα)
  have Hβ':IsUnit (Ideal.Quotient.mk (J F) B):=by
    have H:=Hβ.map E.symm.toRingHom
    change IsUnit (E.symm (E (Ideal.Quotient.mk (J F) B))) at H
    rwa [E.symm_apply_apply] at H
  have Hinit:Ideal.Quotient.mk (J F) (R0^2+AC*S0^2)=Ideal.Quotient.mk (J F) B:=by
    apply E.injective
    change red (R0^2+AC*S0^2)=red B
    simp only [R0,S0,AC,B,map_add,map_mul,map_pow,←AdjoinRoot.mk_C,hred]
    simp only [linP,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,
      hr0,ha0,hs0,hb0,HF]
    rw [←map_mul (AdjoinRoot.mk (F.map bar)),HF]
    change (AdjoinRoot.mk F0 (linP r₀ a₀))^2+
      AdjoinRoot.mk F0 (C (bar A))*(AdjoinRoot.mk F0 (linP s₀ b₀))^2=
        AdjoinRoot.mk F0 (C (bar C0)*(C (bar Z)-X))
    rw [pow_two,pow_two,lin_mul,lin_mul]
    change AdjoinRoot.mk F0 _ + AdjoinRoot.mk F0 (C (bar A))*AdjoinRoot.mk F0 _=AdjoinRoot.mk F0 _
    simp only [←map_mul,←map_add]
    congr 1
    have hL:linP (r₀*r₀-(bar α)^2*a₀*a₀) (r₀*a₀+a₀*r₀-bar α*a₀*a₀)+
      C (bar A)*linP (s₀*s₀-(bar α)^2*b₀*b₀) (s₀*b₀+b₀*s₀-bar α*b₀*b₀)=
      linP (r₀^2-(bar α)^2*a₀^2+bar A*(s₀^2-(bar α)^2*b₀^2))
        (2*r₀*a₀-bar α*a₀^2+bar A*(2*s₀*b₀-bar α*b₀^2)):=by
      simp only [linP,map_mul,map_add,map_sub,map_pow,map_ofNat];ring
    rw [hL,h0,h1]
    simp only [linP,map_mul,map_neg];ring
  letI:=D5FiniteFreeAdic.padic_adjoinRoot_henselian F (D5CubicCompResidue.compQ_monic α)
  obtain ⟨R1,S1,hN,hR,hS⟩:=norm_unit_scale_lift (J F) AC B R0 S0 Hβ' (quotient_two_unit F h2) Hinit
  obtain ⟨r,a,hr⟩:=repr α R1
  obtain ⟨s,b,hs⟩:=repr α S1
  rw [hr,hs] at hN
  obtain ⟨N0,N1⟩:=comp_norm_coeffs _ _ _ _ _ _ _ _ hN
  have Hr: red (AdjoinRoot.mk F (linP r a))=red R0:=by
    change E (Ideal.Quotient.mk (J F) (AdjoinRoot.mk F (linP r a)))=E (Ideal.Quotient.mk (J F) R0)
    rw [←hr,hR]
  have Hs: red (AdjoinRoot.mk F (linP s b))=red S0:=by
    change E (Ideal.Quotient.mk (J F) (AdjoinRoot.mk F (linP s b)))=E (Ideal.Quotient.mk (J F) S0)
    rw [←hs,hS]
  simp only [R0,S0,hred,linP,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,hr0,ha0,hs0,hb0,HF] at Hr Hs
  rw [HF] at Hr Hs
  obtain ⟨hr',ha'⟩:=lin_mk_inj _ _ _ _ _ Hr
  obtain ⟨hs',hb'⟩:=lin_mk_inj _ _ _ _ _ Hs
  exact ⟨r,a,s,b,N0,N1,hr',ha',hs',hb'⟩

#print axioms preserve
end D5PadicCompNormPreserve
