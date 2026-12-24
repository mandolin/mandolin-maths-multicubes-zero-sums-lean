import D5PhaseSwap
namespace D5PadicFullVPhase
set_option maxHeartbeats 600000
open Polynomial D5ResidueCubic D5ActualNormLift D5NormCoeffExact D5NormDivisibility
open D5PadicFullUPhase D5PhaseSwap QuadraticAlgebra
variable {p:ℕ}[Fact p.Prime]

/-- Actual p|V branch, with exchanged factor test and the correct signed
    conjugate cubic phase. The original U,V,X,Y and original order of
    f,g are retained in the final witness. -/
theorem padic_V_full_phase (d V c Z X Y:ℤ_[p])(U:ℤ_[p]ˣ)
    (hV:V∈IsLocalRing.maximalIdeal ℤ_[p])
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (hc:PadicInt.toZMod c≠0)
    (hC:V*Y^2+(U:ℤ_[p])*X^2=c*(Z^3-d))
    (hf:∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (PadicInt.toZMod d)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q ((normPoly c Z U).map PadicInt.toZMod)):
    ∃ r a e g b s T H m:ℤ_[p],
      m=T^2+(U:ℤ_[p])*V*H^2 ∧
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) (U:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-(U:ℤ_[p])*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩ :=by
  have hC':(U:ℤ_[p])*X^2+V*Y^2=c*(Z^3-d):=by rwa [add_comm]
  obtain ⟨r,a,e,t,h,sigma,hs,hh⟩:=padic_U_full_phase d V c Z Y X U hV h2 h3 hd hc hC' hf
  dsimp only at hh
  let T:=1+sigma*t
  let H:=-sigma*h
  let m:=T^2+V*(U:ℤ_[p])*H^2
  let r':=sigma*(T*r)
  let a':=sigma*(T*a-V*H)
  let e':=sigma*(T*e)
  let g':=sigma*((U:ℤ_[p])*H*r)
  let b':=sigma*(T+(U:ℤ_[p])*H*a)
  let s':=sigma*((U:ℤ_[p])*H*e)
  change PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e'*b'-s'*a')≠0 ∧ _ ∧ _ at hh
  obtain ⟨hm,hdlt,hW,hN⟩:=hh
  refine ⟨g',b',s',r',a',e',-T,H,m,?_,hm,?_,?_,?_⟩
  · unfold m
    ring
  · have heq:s'*a'-e'*b'= -(e'*b'-s'*a'):=by ring
    rw [heq,map_neg,neg_ne_zero]
    exact hdlt
  · change AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad g' b' s'))^2+
      AdjoinRoot.of (cubicP d) (U:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r' a' e'))^2=_
    rw [add_comm]
    exact hW
  · exact swap_cubic_phase d (U:ℤ_[p]) V c X Y m T H g' b' s' r' a' e' (Units.ne_zero U) hN

#print axioms padic_V_full_phase
end D5PadicFullVPhase
