import D5PadicD2Deep
namespace D5PadicD2FullPhase
set_option maxHeartbeats 400000
open Polynomial D5NormCoeffExact D5NormDivisibility D5D2ExactResidue D5D2PhaseExact
open D5ActualEtaExists D5ActualPhase D5ActualPhaseQuotient QuadraticAlgebra D5PadicD2Deep
variable {p:ℕ}[Fact p.Prime]

/-- Preserve congruence at full precision when passing to the original
    residue field. No loss of the stronger relation, used separately. -/
theorem deep_to_residue (n:ℕ)(hn:n≠0)(x y:ℤ_[p])
    (h:Ideal.Quotient.mk ((IsLocalRing.maximalIdeal ℤ_[p])^n) x=
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal ℤ_[p])^n) y):
    PadicInt.toZMod x=PadicInt.toZMod y:=by
  have H:x-y∈IsLocalRing.maximalIdeal ℤ_[p]:=Ideal.pow_le_self hn (Ideal.Quotient.eq.mp h)
  have H':PadicInt.toZMod (x-y)=0:=by
    change x-y∈ RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod]
    exact H
  rw [map_sub] at H'
  exact sub_eq_zero.mp H'

/-- Full prescribed D2' at the original exponent and actual same W.
    The sign is fixed, not selected anew, and f's three coefficients
    retain T*L(θ/V) modulo the entire original ideal power. -/
theorem padic_D2_full_phase (d U c Z X Y i3:ℤ_[p])(V:ℤ_[p]ˣ)(n:ℕ)(hn:n≠0)
    (hU:U∈(IsLocalRing.maximalIdeal ℤ_[p])^n)
    (hZ:Z+(V:ℤ_[p])∈(IsLocalRing.maximalIdeal ℤ_[p])^n)
    (hY:Y-(V:ℤ_[p])∈(IsLocalRing.maximalIdeal ℤ_[p])^n)
    (hd:4*d+U^3+(V:ℤ_[p])^3=0)(hc:3*c+4=0)(h3:3*i3=1)
    (h2:(2:ZMod p)≠0)(hcu:IsUnit c)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e t h:ℤ_[p],
      let T:=1+t
      let H:=-h
      let m:=T^2+U*(V:ℤ_[p])*H^2
      let r':=T*r
      let a':=T*a-U*H
      let e':=T*e
      let g':=(V:ℤ_[p])*H*r
      let b':=T+(V:ℤ_[p])*H*a
      let s':=(V:ℤ_[p])*H*e
      let rho:=Ideal.Quotient.mk ((IsLocalRing.maximalIdeal ℤ_[p])^n)
      rho r'=rho T*rho (2*i3) ∧ rho a'=rho T*rho (4*i3*((V⁻¹:ℤ_[p]ˣ):ℤ_[p])) ∧
        rho e'=rho T*rho (-4*i3*((V⁻¹:ℤ_[p]ˣ):ℤ_[p])^2) ∧
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e'*b'-s'*a')≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r' a' e'))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g' b' s'))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r',g'⟩ ⟨(V:ℤ_[p])*a',b'⟩ ⟨(V:ℤ_[p])*e',s'⟩ =
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  obtain ⟨r,a,e,hr,ha,he,hW⟩:=padic_D2_deep d U c Z i3 V n hn hU hZ hd hc h3 h2 hcu
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  let iV:=((V⁻¹:ℤ_[p]ˣ):ℤ_[p])
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  have hu0:bar U=0:=by
    change U∈RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod]
    exact Ideal.pow_le_self hn hU
  have hv0:bar (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have hc0:bar c≠0:=isUnit_iff_ne_zero.mp (hcu.map bar)
  have hy0:bar Y=bar (V:ℤ_[p]):=deep_to_residue n hn Y V (Ideal.Quotient.eq.mpr hY)
  have hz0:bar Z= -bar (V:ℤ_[p]):=by
    have HH:bar (Z+(V:ℤ_[p]))=0:=by
      change Z+(V:ℤ_[p])∈RingHom.ker PadicInt.toZMod
      rw [PadicInt.ker_toZMod]
      exact Ideal.pow_le_self hn hZ
    rw [map_add] at HH
    exact eq_neg_of_add_eq_zero_left HH
  have hd0:4*bar d+(bar (V:ℤ_[p]))^3=0:=by
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero,hu0,zero_pow (by decide:3≠0),add_zero] using congrArg bar hd
  have hc1:3*bar c+4=0:=by simpa only [map_add,map_mul,map_ofNat,map_zero] using congrArg bar hc
  have h31:3*bar i3=1:=by simpa only [map_mul,map_ofNat,map_one] using congrArg bar h3
  have hV1:bar (V:ℤ_[p])*bar iV=1:=by rw [←map_mul];simp [iV]
  have hr0:bar r=2*bar i3:=by simpa only [map_mul,map_ofNat] using deep_to_residue n hn r (2*i3) hr
  have ha0:bar a=4*bar i3*bar iV:=by simpa only [map_mul,map_ofNat] using deep_to_residue n hn a (4*i3*iV) ha
  have he0:bar e= -4*bar i3*(bar iV)^2:=by simpa only [map_neg,map_mul,map_ofNat,map_pow] using deep_to_residue n hn e (-4*i3*iV^2) he
  have hF:N (bar d) (bar r) (bar a) (bar e)=bar c:=by
    rw [hr0,ha0,he0]
    exact (actual_D2_coeffs (bar d) (bar (V:ℤ_[p])) (bar Z) (bar c) (bar i3) (bar iV) h31 hV1 hd0 hc1 hz0).2.2.2
  have he1:bar e≠0:=by
    have hi3:bar i3≠0:=by intro H; simp [H] at h31
    have hiV:bar iV≠0:=by intro H; simp [H] at hV1
    have h4:(4:ZMod p)≠0:=by rw [show (4:ZMod p)=(2:ZMod p)^2 by ring]; exact pow_ne_zero _ h2
    rw [he0]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) hi3) (pow_ne_zero _ hiV)
  have hW' : AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad 0 1 0))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
    have HQ:quad (0:ℤ_[p]) 1 0=Polynomial.X:=by simp [quad]
    rw [HQ]
    exact hW
  let S:ℤ_[p]:=c*(((V:ℤ_[p])*Y)^2+U*(V:ℤ_[p])*X^2)
  have hS0:bar S≠0:=by
    simp only [S,map_mul,map_add,map_pow,hu0,hy0,zero_mul,add_zero]
    exact mul_ne_zero hc0 (pow_ne_zero _ (mul_ne_zero hv0 hv0))
  have hS:IsUnit S:=by
    by_contra Hn
    apply hS0
    change S∈RingHom.ker PadicInt.toZMod
    rw [PadicInt.ker_toZMod]
    exact (IsLocalRing.mem_maximalIdeal S).mpr Hn
  let D:=hS.unit
  obtain ⟨t,h,heta,_,_,hN⟩:=actual_eta_exists U (V:ℤ_[p]) d c Z X Y r a e 0 1 0
    (Units.ne_zero V) hW' hC D hS.unit_spec
  have ht:bar t=1:=D2_eta_sign bar d U (V:ℤ_[p]) c X Y r a e t h hu0 hv0 hc0 hy0 hF hN
  let T:=1+t
  let H:=-h
  let rho:=Ideal.Quotient.mk (I^n)
  have hUρ:rho U=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hU
  obtain ⟨hr',ha',he'⟩:=D2_phase_coeffs rho U T H r a e (2*i3) (4*i3*iV) (-4*i3*iV^2) hUρ hr ha he
  obtain ⟨hm,hdel⟩:=D2_m_delta bar U (V:ℤ_[p]) t h r a e hu0 ht h2 he1
  refine ⟨r,a,e,t,h,hr',ha',he',hm,hdel,?_,?_⟩
  · have Hn:=actual_phase_norm_in_quotient d U (V:ℤ_[p]) c Z T H 1 r a e 0 1 0 (by ring) hW'
    simpa only [mul_zero,zero_mul,sub_zero,add_zero,mul_one,zero_add,one_mul,neg_one_mul] using Hn
  · have Hn:=actual_cubic_phase U (V:ℤ_[p]) d c Y X r a e 0 1 0 t h 1 (Or.inl rfl) heta hN
    simpa only [mul_zero,zero_mul,sub_zero,add_zero,mul_one,zero_add,one_mul,neg_one_mul] using Hn

#print axioms deep_to_residue
#print axioms padic_D2_full_phase
end D5PadicD2FullPhase
