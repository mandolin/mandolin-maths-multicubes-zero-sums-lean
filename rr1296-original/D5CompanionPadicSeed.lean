import D5ActualOneRemaining
import D5PadicGeneralNorm
namespace D5CompanionPadicSeed
open Polynomial D5CubicLinearSplit D5CubicComplement D5CubicCompResidue D5PadicGeneralNorm
open D5NormCoeffExact D5ActualOneRemaining D5SixNormBridge D5OuterLocalBridge D5QuadCompCoeffs
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

theorem comp_unit_coeffs (α A C0 Z:ZP)(hα:PadicInt.toZMod α≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hA:PadicInt.toZMod A≠0)(hC0:PadicInt.toZMod C0≠0)
    (hQ:(PadicInt.toZMod Z)^2+PadicInt.toZMod α*PadicInt.toZMod Z+(PadicInt.toZMod α)^2≠0):
    ∃ a b c e:ZP,
      a^2-α^2*b^2+A*(c^2-α^2*e^2)=C0*Z ∧
      2*a*b-α*b^2+A*(2*c*e-α*e^2)= -C0:=by
  let bar:ZP→+*ZMod p:=PadicInt.toZMod
  let F:=compQ α
  let B:=C C0*(C Z-X)
  have hF:F.map bar=compQ (bar α):=by simp [F,compQ]
  have Hsep:(F.map bar).Separable:=by rw [hF];exact compQ_separable _ hα h3
  have Hbeta:IsUnit (AdjoinRoot.mk (F.map bar) (B.map bar)):=by
    rw [hF]
    simp only [B,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_mul,map_sub,AdjoinRoot.mk_C]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr hC0).map (AdjoinRoot.of _)
    · exact complement_linear_unit _ _ (isUnit_iff_ne_zero.mpr hQ)
  obtain ⟨r,s,rs⟩:=padic_monic_unit_norm F B A (compQ_monic α) Hsep hA h2 Hbeta
  obtain ⟨a,b,ha⟩:=repr α r
  obtain ⟨c,e,hc⟩:=repr α s
  rw [ha,hc] at rs
  exact ⟨a,b,c,e,comp_norm_coeffs α A C0 Z a b c e rs⟩

/-- Actual Qp companion factor norm from lifted integral coefficients,
    then original beta seed by the one remaining linear factor.
    No p>18 bound: this is existence for Hasse, not Delta guards. -/
theorem actual_one_bad_unit_seed (α A C0 Z:ZP)(h k:KP)
    (hα:PadicInt.toZMod α≠0)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hA:PadicInt.toZMod A≠0)(hC0:PadicInt.toZMod C0≠0)(hZ:PadicInt.toZMod Z=PadicInt.toZMod α)
    (hn:(Z:KP)^3-(α:KP)^3≠0)(hH:h^2+(A:KP)*k^2=(C0:KP)*((Z:KP)^3-(α:KP)^3)):
    ∃ w:Six ((α:KP)^3) (A:KP),w*star w=beta ((α:KP)^3) (A:KP) (C0:KP) (Z:KP):=by
  have hQ:(PadicInt.toZMod Z)^2+PadicInt.toZMod α*PadicInt.toZMod Z+(PadicInt.toZMod α)^2≠0:=by
    rw [hZ]
    have E:(PadicInt.toZMod α)^2+PadicInt.toZMod α*PadicInt.toZMod α+(PadicInt.toZMod α)^2=3*(PadicInt.toZMod α)^2:=by ring
    rw [E]
    exact mul_ne_zero h3 (pow_ne_zero _ hα)
  obtain ⟨a,b,c,e,h0,h1⟩:=comp_unit_coeffs α A C0 Z hα h2 h3 hA hC0 hQ
  have ha':(α:KP)≠0:=by
    intro H
    have E:α=0:=not_ne_iff.mp (fun hn=>PadicInt.coe_ne_zero.mpr hn H)
    exact hα (by rw [E,map_zero])
  have hc':(C0:KP)≠0:=by
    intro H
    have E:C0=0:=not_ne_iff.mp (fun hn=>PadicInt.coe_ne_zero.mpr hn H)
    exact hC0 (by rw [E,map_zero])
  apply actual_companion_recovers_beta ((α:KP)^3) (α:KP) (A:KP) (C0:KP) (Z:KP) h k rfl ha' (by norm_num) hc' hn hH
  refine ⟨AdjoinRoot.mk (compQ (α:KP)) (linP (a:KP) (b:KP)),AdjoinRoot.mk (compQ (α:KP)) (linP (c:KP) (e:KP)),?_⟩
  have H0:(a:KP)^2-(α:KP)^2*(b:KP)^2+(A:KP)*((c:KP)^2-(α:KP)^2*(e:KP)^2)=(C0:KP)*(Z:KP):=by
    have E:=congrArg (PadicInt.Coe.ringHom (p:=p)) h0
    simp only [map_add,map_sub,map_mul,map_pow] at E
    exact E
  have H1:2*(a:KP)*(b:KP)-(α:KP)*(b:KP)^2+(A:KP)*(2*(c:KP)*(e:KP)-(α:KP)*(e:KP)^2)= -(C0:KP):=by
    have E:=congrArg (PadicInt.Coe.ringHom (p:=p)) h1
    simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat] at E
    exact E
  rw [pow_two,pow_two,lin_mul,lin_mul]
  change AdjoinRoot.mk _ _+AdjoinRoot.mk _ (C (A:KP))*AdjoinRoot.mk _ _=_
  simp only [←map_mul,←map_add]
  congr 1
  have E:linP ((a:KP)*(a:KP)-(α:KP)^2*(b:KP)*(b:KP)) ((a:KP)*(b:KP)+(b:KP)*(a:KP)-(α:KP)*(b:KP)*(b:KP))+
    C (A:KP)*linP ((c:KP)*(c:KP)-(α:KP)^2*(e:KP)*(e:KP)) ((c:KP)*(e:KP)+(e:KP)*(c:KP)-(α:KP)*(e:KP)*(e:KP))=
    linP ((C0:KP)*(Z:KP)) (-(C0:KP)):=by
    simp only [linP,map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
    have E0:=congrArg (C:KP→+*Polynomial KP) H0
    have E1:=congrArg (C:KP→+*Polynomial KP) H1
    simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat] at E0 E1
    linear_combination E0+X*E1
  rw [E]
  simp only [linP,map_mul,map_neg]
  ring

#print axioms comp_unit_coeffs
#print axioms actual_one_bad_unit_seed
end D5CompanionPadicSeed

