import D5PadicNonsplitOneBad
namespace D5PadicNonsplitOneBadFull
set_option maxHeartbeats 2000000
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility D5PadicNonsplitOneBad D5PadicSuppliedEtaPhase
variable {p:ℕ}[Fact p.Prime]
theorem padic_nonsplit_one_bad_full (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hd:PadicInt.toZMod d≠0)(hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hB:(PadicInt.toZMod Z)^3=PadicInt.toZMod d)
    (hAn:∀ x y:ZMod p,x^2+PadicInt.toZMod (U*(V:ℤ_[p]))*y^2=0→x=0∧y=0)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H m:ℤ_[p],m=T^2+U*(V:ℤ_[p])*H^2 ∧
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩=
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  obtain ⟨r,a,e,g,b,s,t,h,hn,hDel,hW,hN⟩:=
    padic_nonsplit_one_bad_eta d U c Z X Y V hp h2 h3 hd hU hc hB hAn hC
  have hN':let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩=
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*⟨t,h⟩:=by
    let P:ℤ_[p]→Prop:=fun k=>
      let Q:=QuadraticAlgebra ℤ_[p] k 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩=
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*⟨t,h⟩
    have E: -(U*(V:ℤ_[p]))= -U*(V:ℤ_[p]):=(neg_mul U (V:ℤ_[p])).symm
    exact Eq.mp (congrArg P E) hN
  obtain ⟨sigma,hs,hw⟩:=padic_supplied_eta_phase d U c Z X Y r a e g b s t h V h2 hn hN' hW hDel
  let T:=1+sigma*t
  let H:=-sigma*h
  let m:=T^2+U*(V:ℤ_[p])*H^2
  refine ⟨sigma*(T*r-U*H*g),sigma*(T*a-U*H*b),sigma*(T*e-U*H*s),
    sigma*(T*g+(V:ℤ_[p])*H*r),sigma*(T*b+(V:ℤ_[p])*H*a),sigma*(T*s+(V:ℤ_[p])*H*e),T,H,m,rfl,?_⟩
  exact hw

#print axioms padic_nonsplit_one_bad_full
end D5PadicNonsplitOneBadFull
