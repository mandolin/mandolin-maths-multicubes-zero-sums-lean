import D5TraceUnitNorm
namespace D5CharTwoSquare
open Polynomial D5GeneralSquareCRT

/-- In the actual finite characteristic-two factor fields every
    element is square; unit retains a unit square root. -/
theorem poly_char2_square (P q:Polynomial (ZMod 2))(hm:P.Monic)(hs:P.Separable)
    (h:IsUnit (AdjoinRoot.mk P q)):
    ∃ a:AdjoinRoot P,IsUnit a∧a^2=AdjoinRoot.mk P q:=by
  classical
  apply poly_factor_square P q hm hs
  intro f hf hfm hfd
  letI:Fact (Irreducible f):=⟨hf⟩
  let e:AdjoinRoot f≃ₗ[ZMod 2] (Fin f.natDegree→ZMod 2):=(AdjoinRoot.powerBasisAux' hfm).equivFun
  letI:Finite (AdjoinRoot f):=Finite.of_injective e e.injective
  have Htwo:(2:AdjoinRoot f)=0:=by
    rw [←map_ofNat (AdjoinRoot.of f) 2]
    change AdjoinRoot.of f (2:ZMod 2)=0
    rw [show (2:ZMod 2)=0 by decide,map_zero]
  have Hsq:Function.Injective (fun x:AdjoinRoot f=>x^2):=by
    intro x y hxy
    have H:(x-y)^2=0:=by linear_combination hxy-(x*y)*Htwo+(y^2)*Htwo
    apply sub_eq_zero.mp
    by_contra h
    exact pow_ne_zero 2 h H
  obtain ⟨a,ha⟩:=(Finite.injective_iff_surjective.mp Hsq) (AdjoinRoot.mk f q)
  change a^2=AdjoinRoot.mk f q at ha
  have Hu:IsUnit (AdjoinRoot.mk f q):=D5FactorUnitBridge.factor_unit P f q hfd h
  rw [←ha,pow_two] at Hu
  exact ⟨a,isUnit_of_mul_isUnit_left Hu,ha⟩
#print axioms poly_char2_square
end D5CharTwoSquare

