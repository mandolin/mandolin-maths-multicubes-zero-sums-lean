import D5PadicCubicUnitDelta
namespace D5PadicCubicUnitFull
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility
open D5PadicCubicUnitDelta D5PadicGeneralUnitPhase
variable {p:ℕ}[Fact p.Prime]

/-- The full general β-unit branch of §4(ii), including nonsplit:
    exact same original W, actual integral norm pair, genuine Delta
    selection and actual phase with m,Delta residue units, all without
    supplying a separate local solution or nonzero polynomial premise. -/
theorem padic_cubic_unit_full_phase (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hB:(PadicInt.toZMod Z)^3-PadicInt.toZMod d≠0)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H m:ℤ_[p],m=T^2+U*(V:ℤ_[p])*H^2 ∧
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩ =
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  obtain ⟨r,a,e,g,b,s,hDel,hNorm⟩:=padic_cubic_unit_delta d U c Z V hp h2 h3 hd hU hc hB
  obtain ⟨t,h,sigma,hs,hw⟩:=padic_general_unit_phase d U c Z X Y r a e g b s V h2 hc hB hC hNorm hDel
  let T:=1+sigma*t
  let H:=-sigma*h
  let m:=T^2+U*(V:ℤ_[p])*H^2
  refine ⟨sigma*(T*r-U*H*g),sigma*(T*a-U*H*b),sigma*(T*e-U*H*s),
    sigma*(T*g+(V:ℤ_[p])*H*r),sigma*(T*b+(V:ℤ_[p])*H*a),sigma*(T*s+(V:ℤ_[p])*H*e),T,H,m,rfl,?_⟩
  exact hw

#print axioms padic_cubic_unit_full_phase
end D5PadicCubicUnitFull
