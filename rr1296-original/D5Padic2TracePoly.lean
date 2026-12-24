import D5CharTwoSquare
namespace D5Padic2TracePoly
open Polynomial D5PadicResidue D5FiniteFreeAdic D5CharTwoSquare D5TraceUnitNorm
variable [Fact (Nat.Prime 2)]

/-- At p2, lift true quadratic trace norm in any actual monic algebra
    with separable residual polynomial and beta unit. -/
theorem padic2_trace_poly (F B:Polynomial ℤ_[2])(q:ℤ_[2]ˣ)(hm:F.Monic)
    (hs:(F.map PadicInt.toZMod).Separable)
    (hB:IsUnit (AdjoinRoot.mk (F.map PadicInt.toZMod) (B.map PadicInt.toZMod))):
    ∃ a b:AdjoinRoot F,a^2+a*b+AdjoinRoot.of F (q:ℤ_[2])*b^2=AdjoinRoot.mk F B:=by
  let I:=J F
  let E:=reduceEquiv F
  let v:=AdjoinRoot.mk F B
  let qu:=(Units.map (AdjoinRoot.of F).toMonoidHom q)
  obtain ⟨r,hr,hR⟩:=poly_char2_square (F.map PadicInt.toZMod) (B.map PadicInt.toZMod) (hm.map _) hs hB
  obtain ⟨a0,ha0⟩:=Ideal.Quotient.mk_surjective (E.symm r)
  have H0:Ideal.Quotient.mk I (a0^2)=Ideal.Quotient.mk I v:=by
    apply E.injective
    rw [map_pow,ha0,map_pow,E.apply_symm_apply,hR]
    exact (reduceEquiv_mk F B).symm
  have hV:IsUnit (Ideal.Quotient.mk I v):=by
    have H:=hB.map E.symm.toRingHom
    change IsUnit (E.symm (AdjoinRoot.mk (F.map PadicInt.toZMod) (B.map PadicInt.toZMod))) at H
    rw [←reduceEquiv_mk F B,E.symm_apply_apply] at H
    exact H
  letI:=padic_adjoinRoot_henselian F hm
  exact trace_unit_lift I qu v a0 hV H0
#print axioms padic2_trace_poly
end D5Padic2TracePoly

