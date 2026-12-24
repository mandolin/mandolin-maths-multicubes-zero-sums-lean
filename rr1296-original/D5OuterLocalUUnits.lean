import D5OuterLocalBridge
import D5PadicDZeroSplit
namespace D5OuterLocalUUnits
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5OuterLocalBridge
open D5NormCoeffExact D5NormDivisibility
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
noncomputable abbrev i : ZP→+*KP:=PadicInt.Coe.ringHom

/-- Actual §4 local integral phase witness, including m and Delta
    guards in the original residue field, preserved into Q_p. -/
def PhaseWitness (d U V c Z X Y r a e g b s T H m:ZP):Prop:=
  m=T^2+U*V*H^2 ∧ PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
  AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
    AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
  let B:=QuadraticAlgebra ZP (-U*V) 0
  N (QuadraticAlgebra.C d:B) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩=
    (QuadraticAlgebra.C (c*V):B)*⟨V*Y,X⟩*(QuadraticAlgebra.C m:B)*⟨T,H⟩

theorem integral_phase_outer (d U V c Z X Y r a e g b s T H m:ZP)
    (h:PhaseWitness d U V c Z X Y r a e g b s T H m):
    let W:=localW (i d) (i U) (i V) (i r) (i a) (i e) (i g) (i b) (i s)
    let L:=lambda (i U) (i V) (i T) (i H)
    let H0:Q (i U*i V):=QuadraticAlgebra.C (i c*i V)*⟨i V*i Y,i X⟩
    IsUnit L ∧ PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
    W*star W=(scalar (i d) (i U*i V) L*star (scalar (i d) (i U*i V) L))*beta (i d) (i U*i V) (i c*i V) (i Z) ∧
    sixNorm (i d) (i U*i V) W=(L*star L)*L*H0:=by
  rcases h with ⟨hm,hm0,hD,hW,hN⟩
  have HM:i m=(i T)^2+i U*i V*(i H)^2:=by
    simpa only [map_add,map_mul,map_pow] using congrArg i hm
  have hmf:(i m:KP)≠0:=by
    intro H
    have Hz:m=0:=by
      apply Subtype.coe_injective
      exact H
    exact hm0 (by rw [Hz,map_zero])
  have hL:IsUnit (lambda (i U) (i V) (i T) (i H)):=by
    apply isUnit_of_mul_isUnit_left (y:=star (lambda (i U) (i V) (i T) (i H)))
    rw [lambda_norm _ _ _ _ _ HM]
    exact (isUnit_iff_ne_zero.mpr hmf).map (algebraMap KP (Q (i U*i V)))
  have HW:=forward_norm_integral i d U V (c*m) Z r a e g b s hW
  rw [map_mul] at HW
  exact ⟨hL,hm0,hD,field_norm_to_six _ _ _ _ _ _ _ _ _ _ _ _ _ _ HM HW,
    phase_det_to_six i d U V c X Y r a e g b s T H m hN hm⟩

/-- Whole p>18 unit U,V,c branch: the actual already constructed §4
    witness gives the OUTER phase's two exact norm hypotheses.
    No guessed square root, no independent β or phase choice. -/
theorem padic_UV_outer (d U c Z X Y:ZP)(V:ZPˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hdExact:4*d= - (U^3+(V:ZP)^3))
    (hNot:¬(PadicInt.toZMod X=0∧PadicInt.toZMod Y=0∧PadicInt.toZMod Z=0))
    (hC:(V:ZP)*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H m:ZP,
      let W:=localW (i d) (i U) (i (V:ZP)) (i r) (i a) (i e) (i g) (i b) (i s)
      let L:=lambda (i U) (i (V:ZP)) (i T) (i H)
      let H0:Q (i U*i (V:ZP)):=QuadraticAlgebra.C (i c*i (V:ZP))*⟨i (V:ZP)*i Y,i X⟩
      IsUnit L ∧ PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      W*star W=(scalar (i d) (i U*i (V:ZP)) L*star (scalar (i d) (i U*i (V:ZP)) L))*
        beta (i d) (i U*i (V:ZP)) (i c*i (V:ZP)) (i Z) ∧
      sixNorm (i d) (i U*i (V:ZP)) W=(L*star L)*L*H0:=by
  obtain ⟨r,a,e,g,b,s,T,H,m,h⟩:=D5PadicDZeroSplit.padic_general_UV_units_complete d U c Z X Y V hp h2 h3 hU hc hdExact hNot hC
  exact ⟨r,a,e,g,b,s,T,H,m,integral_phase_outer d U V c Z X Y r a e g b s T H m h⟩

#print axioms integral_phase_outer
#print axioms padic_UV_outer
end D5OuterLocalUUnits
