import D5SameTargetNonunit
namespace D5RaySquareScaled
open Polynomial D5ResidueCubic D5ActualNormLift
variable {K:Type*}[Field K]

/-- Exact normalized ray square-unit test is transported through
    θ_normal=θ/V to each actual original cubic factor. -/
theorem factor_square_scale (d0 d c z Z V:K)(hV:V≠0)(hd:d=V^3*d0)(hz:Z=V*z)
    (hd0:d0≠0)(h3:(3:K)≠0)
    (h:∀ q:Polynomial K,Irreducible q→q.Monic→q∣cub d0→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q (C c*(C z-X))):
    ∀ q:Polynomial K,Irreducible q→q.Monic→q∣cub d→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q (C (V⁻¹*c)*(C Z-X)):=by
  obtain ⟨r,hu,hr⟩:=D5ActualCubicFactors.actual_factor_square_unit d0 hd0 h3 (C c*(C z-X)) h
  intro q hq hm hdiv
  let of:=AdjoinRoot.of q
  let theta:=AdjoinRoot.root q
  have htheta:theta^3=of d:=by
    have H:AdjoinRoot.mk q (cub d)=0:=AdjoinRoot.mk_eq_zero.mpr hdiv
    change AdjoinRoot.mk q (X^3-C d)=0 at H
    rw [map_sub,map_pow,AdjoinRoot.mk_C] at H
    exact sub_eq_zero.mp H
  have ha:(cub d0).eval₂ of (of V⁻¹*theta)=0:=by
    unfold cub
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,mul_pow,htheta,←map_pow,←map_mul,hd]
    have H:V⁻¹^3*(V^3*d0)=d0:=by field_simp
    rw [H,sub_self]
  let f:=AdjoinRoot.lift of (of V⁻¹*theta) ha
  refine ⟨f r,hu.map f,?_⟩
  rw [←map_pow,hr]
  change AdjoinRoot.lift of (of V⁻¹*theta) ha (AdjoinRoot.mk (cub d0) (C c*(C z-X)))=_
  rw [AdjoinRoot.lift_mk,eval₂_mul,eval₂_C,eval₂_sub,eval₂_C,eval₂_X]
  simp only [map_mul,map_sub,AdjoinRoot.mk_C]
  change of c*(of z-of V⁻¹*theta)=of V⁻¹*of c*(of Z-theta)
  rw [hz,map_mul]
  have hVV:of V⁻¹*of V=1:=by rw [←map_mul,inv_mul_cancel₀ hV,map_one]
  calc
    _=of c*of z-of c*of V⁻¹*theta:=by ring
    _=of c*(of V⁻¹*of V)*of z-of c*of V⁻¹*theta:=by rw [hVV,mul_one]
    _=_:=by ring

variable {p:ℕ}[Fact p.Prime]

/-- Original p|U source uses actual Zp unit V and same Z/c. The
    normalized monic test at d0=-1/4 transfers to precisely normPoly
    mapped into each original residual cubic factor (not a new test). -/
theorem normalized_U_square_test (d U c Z:ℤ_[p])(V:ℤ_[p]ˣ)
    (hU:PadicInt.toZMod U=0)(hD:4*d= -(U^3+(V:ℤ_[p])^3))
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (h:∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (-1/4)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q
        (C (PadicInt.toZMod c)*(C (PadicInt.toZMod Z/PadicInt.toZMod (V:ℤ_[p]))-X))):
    ∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (PadicInt.toZMod d)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q ((normPoly c Z V).map PadicInt.toZMod):=by
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  let v:=bar (V:ℤ_[p])
  have hv:v≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have h4:(4:ZMod p)≠0:=by rw [show (4:ZMod p)=(2:ZMod p)^2 by ring];exact pow_ne_zero _ h2
  have hd:bar d=v^3*(-1/4):=by
    have hu0:bar U=0:=hU
    have E:=congrArg bar hD
    simp only [map_mul,map_pow,map_ofNat,map_add,map_neg,hu0,zero_pow (by decide:3≠0),zero_add] at E
    field_simp
    linear_combination E
  have h0:(-1/4:ZMod p)≠0:=div_ne_zero (neg_ne_zero.mpr one_ne_zero) h4
  have hz:bar Z=v*(bar Z/v):=by field_simp
  have H:=factor_square_scale (-1/4:ZMod p) (bar d) (bar c) (bar Z/v) (bar Z) v hv hd hz h0 h3 h
  have hi:bar ((V⁻¹:ℤ_[p]ˣ):ℤ_[p])=v⁻¹:=by
    have E:v*bar ((V⁻¹:ℤ_[p]ˣ):ℤ_[p])=1:=by
      dsimp only [v]
      rw [←map_mul,Units.mul_inv,map_one]
    apply mul_left_cancel₀ hv
    rw [E,mul_inv_cancel₀ hv]
  have HE:(normPoly c Z V).map bar=C (v⁻¹*bar c)*(C (bar Z)-X):=by
    simp only [normPoly,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_mul,hi]
  intro q hq hm hdiv
  rw [HE]
  exact H q hq hm hdiv

#print axioms factor_square_scale
#print axioms normalized_U_square_test
end D5RaySquareScaled
