import D5GeneralUnitPhase
namespace D5PadicGeneralUnitPhase
open Polynomial D5NormCoeffExact D5NormDivisibility D5ActualEtaExists D5ActualPhase D5ActualPhaseQuotient
open D5GeneralUnitPhase QuadraticAlgebra
variable {p:ℕ}[Fact p.Prime]

/-- Actual general beta-unit phase for a same-target norm witness with
    Delta already a residue unit. Applies also to nonsplit and U,V unit.
    The separate Cayley finite-field selection must supply that Delta. -/
theorem padic_general_unit_phase (d U c Z X Y r a e g b s:ℤ_[p])(V:ℤ_[p]ˣ)
    (h2:(2:ZMod p)≠0)(hc:PadicInt.toZMod c≠0)
    (hB:(PadicInt.toZMod Z)^3-PadicInt.toZMod d≠0)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d))
    (hW:AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)))
    (hDelta:PadicInt.toZMod (e*b-s*a)≠0):
    ∃ t h sigma:ℤ_[p],(sigma=1∨sigma= -1) ∧
      let T:=1+sigma*t
      let H:=-sigma*h
      let m:=T^2+U*(V:ℤ_[p])*H^2
      let r':=sigma*(T*r-U*H*g)
      let a':=sigma*(T*a-U*H*b)
      let e':=sigma*(T*e-U*H*s)
      let g':=sigma*(T*g+(V:ℤ_[p])*H*r)
      let b':=sigma*(T*b+(V:ℤ_[p])*H*a)
      let s':=sigma*(T*s+(V:ℤ_[p])*H*e)
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e'*b'-s'*a')≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r' a' e'))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g' b' s'))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r',g'⟩ ⟨(V:ℤ_[p])*a',b'⟩ ⟨(V:ℤ_[p])*e',s'⟩ =
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  have hv:bar (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  let S:ℤ_[p]:=c*(((V:ℤ_[p])*Y)^2+U*(V:ℤ_[p])*X^2)
  have HS:S=c^2*(V:ℤ_[p])*(Z^3-d):=by
    unfold S
    linear_combination (c*(V:ℤ_[p]))*hC
  have hS0:bar S≠0:=by
    rw [HS,map_mul,map_mul,map_pow,map_sub,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) hv) hB
  have hS:IsUnit S:=D5PadicSplitUnits.unit_of_residue_ne_zero _ hS0
  let D:=hS.unit
  obtain ⟨t,h,hn,_,_,hN⟩:=actual_eta_exists U (V:ℤ_[p]) d c Z X Y r a e g b s
    (Units.ne_zero V) hW hC D hS.unit_spec
  have Hnorm:=congrArg bar hn
  simp only [map_add,map_mul,map_pow,map_one] at Hnorm
  have hD0:bar e*bar b-bar s*bar a≠0:=by
    simpa only [map_sub,map_mul] using hDelta
  obtain ⟨s0,hs0,hm0,hd0⟩:=residue_general_phase (bar t) (bar h) (bar U) (bar (V:ℤ_[p]))
    (bar a) (bar b) (bar e) (bar s) Hnorm h2 hD0
  have HSig:∃ sigma:ℤ_[p],(sigma=1∨sigma= -1) ∧ bar sigma=s0:=by
    rcases hs0 with h | h
    · exact ⟨1,Or.inl rfl,by rw [h,map_one]⟩
    · exact ⟨-1,Or.inr rfl,by rw [h,map_neg,map_one]⟩
  obtain ⟨sigma,hs,hbar⟩:=HSig
  have hs2:sigma^2=1:=by rcases hs with h | h <;> simp [h]
  let T:=1+sigma*t
  let H:=-sigma*h
  let m:=T^2+U*(V:ℤ_[p])*H^2
  have hm:bar m≠0:=by
    dsimp [m,T,H]
    simp only [map_add,map_mul,map_pow,map_neg,map_one,hbar]
    exact hm0
  refine ⟨t,h,sigma,hs,hm,?_,?_,?_⟩
  · change bar (sigma*(T*e-U*H*s)*(sigma*(T*b+(V:ℤ_[p])*H*a))-
        sigma*(T*s+(V:ℤ_[p])*H*e)*(sigma*(T*a-U*H*b)))≠0
    have HD:sigma*(T*e-U*H*s)*(sigma*(T*b+(V:ℤ_[p])*H*a))-
        sigma*(T*s+(V:ℤ_[p])*H*e)*(sigma*(T*a-U*H*b))=m*(e*b-s*a):=by
      unfold m
      linear_combination ((T^2+U*(V:ℤ_[p])*H^2)*(e*b-s*a))*hs2
    rw [HD,map_mul]
    exact mul_ne_zero hm hDelta
  · exact actual_phase_norm_in_quotient d U (V:ℤ_[p]) c Z T H sigma r a e g b s hs2 hW
  · exact actual_cubic_phase U (V:ℤ_[p]) d c Y X r a e g b s t h sigma hs hn hN

#print axioms padic_general_unit_phase
end D5PadicGeneralUnitPhase
