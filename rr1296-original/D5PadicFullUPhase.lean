import D5ActualPhaseQuotient
namespace D5PadicFullUPhase
open Polynomial D5ResidueCubic D5ActualNormLift D5PadicEtaDelta D5NormPhaseMatrix
open D5NormDivisibility D5ActualPhase D5ActualPhaseQuotient D5NormCoeffExact QuadraticAlgebra
variable {p:ℕ}[Fact p.Prime]

/-- Full §4(i) local p|U branch, regular cubic residue and unit-square
    factors. One original W gives one norm-phase witness, with both
    m and Delta units mod p. All coefficients are actual padic integers. -/
theorem padic_U_full_phase (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hU:U∈IsLocalRing.maximalIdeal ℤ_[p])
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (hc:PadicInt.toZMod c≠0)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d))
    (hf:∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (PadicInt.toZMod d)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q ((normPoly c Z V).map PadicInt.toZMod)):
    ∃ r a e t h sigma:ℤ_[p],(sigma=1∨sigma= -1) ∧
      let T:=1+sigma*t
      let H:=-sigma*h
      let m:=T^2+U*(V:ℤ_[p])*H^2
      let r':=sigma*(T*r)
      let a':=sigma*(T*a-U*H)
      let e':=sigma*(T*e)
      let g':=sigma*((V:ℤ_[p])*H*r)
      let b':=sigma*(T+(V:ℤ_[p])*H*a)
      let s':=sigma*((V:ℤ_[p])*H*e)
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e'*b'-s'*a')≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r' a' e'))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g' b' s'))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r',g'⟩ ⟨(V:ℤ_[p])*a',b'⟩ ⟨(V:ℤ_[p])*e',s'⟩ =
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  obtain ⟨r,a,e,t,h,he,hW,hn,hN⟩:=padic_U_eta_delta d U c Z X Y V hU h2 h3 hd hc hC hf
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  have hU0:bar U=0:=by rw [←RingHom.mem_ker,PadicInt.ker_toZMod]; exact hU
  have Hnorm:=congrArg bar hn
  simp only [map_add,map_mul,map_pow,map_one] at Hnorm
  obtain ⟨s0,hs0,ht0,hm0⟩:=residue_sign_choice (bar t) (bar h) (bar U) (bar (V:ℤ_[p])) hU0 Hnorm h2
  have HS:∃ sigma:ℤ_[p],(sigma=1∨sigma= -1) ∧ bar sigma=s0:=by
    rcases hs0 with h | h
    · exact ⟨1,Or.inl rfl,by rw [h,map_one]⟩
    · exact ⟨-1,Or.inr rfl,by rw [h,map_neg,map_one]⟩
  obtain ⟨sigma,hs,hbar⟩:=HS
  have hs2:sigma^2=1:=by rcases hs with h | h <;> simp [h]
  let T:=1+sigma*t
  let H:=-sigma*h
  let m:=T^2+U*(V:ℤ_[p])*H^2
  have hm:bar m≠0:=by
    dsimp [m,T,H]
    simp only [map_add,map_mul,map_pow,map_neg,map_one,hbar]
    exact hm0
  refine ⟨r,a,e,t,h,sigma,hs,hm,?_,?_,?_⟩
  · change bar (sigma*(T*e)*(sigma*(T+(V:ℤ_[p])*H*a))-
        sigma*((V:ℤ_[p])*H*e)*(sigma*(T*a-U*H)))≠0
    have HD:sigma*(T*e)*(sigma*(T+(V:ℤ_[p])*H*a))-
        sigma*((V:ℤ_[p])*H*e)*(sigma*(T*a-U*H))=m*e:=by
      unfold m
      linear_combination ((T^2+U*(V:ℤ_[p])*H^2)*e)*hs2
    rw [HD,map_mul]
    exact mul_ne_zero hm he
  · have Hn:=actual_phase_norm_in_quotient d U (V:ℤ_[p]) c Z T H sigma r a e 0 1 0 hs2 hW
    simpa only [mul_zero,zero_mul,sub_zero,add_zero,mul_one,zero_add] using Hn
  · have Hn:=actual_cubic_phase U (V:ℤ_[p]) d c Y X r a e 0 1 0 t h sigma hs hn hN
    simpa only [mul_zero,zero_mul,sub_zero,add_zero,mul_one,zero_add] using Hn

#print axioms padic_U_full_phase
end D5PadicFullUPhase
