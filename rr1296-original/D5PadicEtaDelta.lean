import D5ActualEtaExists
namespace D5PadicEtaDelta
open Polynomial D5ResidueCubic D5ActualPadicNorm D5ActualNormLift D5ActualNormDelta
open D5NormUnitH D5ActualEtaExists D5NormCoeffExact D5NormDivisibility QuadraticAlgebra
variable {p:ℕ}[Fact p.Prime]

/-- Complete actual local unphased witness and its integral eta at
    U vanishing and p odd prime not 3. The same factor-square test
    supplies f, Delta, H-unit and norm-one eta on the original target. -/
theorem padic_U_eta_delta (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hU:U∈IsLocalRing.maximalIdeal ℤ_[p])
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (hc:PadicInt.toZMod c≠0)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d))
    (hf:∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (PadicInt.toZMod d)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q ((normPoly c Z V).map PadicInt.toZMod)):
    ∃ r a e t h:ℤ_[p],PadicInt.toZMod e≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad 0 1 0))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      t^2+U*(V:ℤ_[p])*h^2=1 ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,0⟩ ⟨(V:ℤ_[p])*a,1⟩ ⟨(V:ℤ_[p])*e,0⟩ =
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*⟨t,h⟩:=by
  obtain ⟨r,a,e,he,hW⟩:=actual_U_norm_delta d U c Z V hU h2 h3 hd hc hf
  have hW' : AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad 0 1 0))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
    have HQ:quad (0:ℤ_[p]) 1 0=Polynomial.X:=by simp [quad]
    rw [HQ]
    exact hW
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  have hU0:bar U=0:=by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod]
    exact hU
  have hV0:bar (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have HZ:bar Z^3-bar d≠0:=by
    apply actual_factor_unit_no_root (bar d) (bar Z) (bar (((V⁻¹:ℤ_[p]ˣ):ℤ_[p])*c))
    intro q hq hqm hqd
    obtain ⟨x,hx,hx2⟩:=hf q hq hqm hqd
    refine ⟨x,hx,?_⟩
    have HP:(normPoly c Z V).map PadicInt.toZMod=
        C (bar (((V⁻¹:ℤ_[p]ˣ):ℤ_[p])*c))*(C (bar Z)-Polynomial.X):=by
      simp [normPoly,bar]
    rw [HP] at hx2
    exact hx2
  have HC:=congrArg bar hC
  simp only [map_add,map_mul,map_pow,map_sub] at HC
  obtain ⟨hY0,hH0⟩:=actual_H_unit_at_U_zero (bar U) (bar (V:ℤ_[p])) (bar X) (bar Y) (bar Z)
    (bar d) (bar c) hU0 hV0 hc HC HZ
  let S:ℤ_[p]:=c*(((V:ℤ_[p])*Y)^2+U*(V:ℤ_[p])*X^2)
  have hS0:bar S≠0:=by
    simp only [S,map_mul,map_add,map_pow]
    exact mul_ne_zero hc hH0
  have hS:IsUnit S:=by
    by_contra Hn
    apply hS0
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod]
    exact (IsLocalRing.mem_maximalIdeal S).mpr Hn
  let D:=hS.unit
  obtain ⟨t,h,hn,_,_,hN⟩:=actual_eta_exists U (V:ℤ_[p]) d c Z X Y r a e 0 1 0
    (Units.ne_zero V) hW' hC D hS.unit_spec
  exact ⟨r,a,e,t,h,he,hW',hn,hN⟩

#print axioms padic_U_eta_delta
end D5PadicEtaDelta
