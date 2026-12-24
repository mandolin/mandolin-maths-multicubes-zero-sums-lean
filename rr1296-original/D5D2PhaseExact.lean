import D5D2ExactResidue
namespace D5D2PhaseExact
open D5NormDivisibility D5QuadraticCubicNorm QuadraticAlgebra

variable {R:Type*}[CommRing R] {F:Type*}[Field F]

/-- The D2 prescribed root already has the correct sign: comparing the
    actual cubic norm's real coordinate gives eta_0=1 mod p. -/
theorem D2_eta_sign (bar:R→+*F)(d U V c X Y r a e t h:R)
    (hU:bar U=0)(hV:bar V≠0)(hc:bar c≠0)(hY:bar Y=bar V)
    (hF:N (bar d) (bar r) (bar a) (bar e)=bar c)
    (hN:N (QuadraticAlgebra.C d : QuadraticAlgebra R (-U*V) 0)
      ⟨V*r,0⟩ ⟨V*a,1⟩ ⟨V*e,0⟩ =
      (QuadraticAlgebra.C (c*V):QuadraticAlgebra R (-U*V) 0)*⟨V*Y,X⟩*⟨t,h⟩):
    bar t=1 :=by
  rw [actual_N_Q] at hN
  have hr:=congrArg QuadraticAlgebra.re hN
  simp only [re_mul,im_mul,re_C,im_C] at hr
  have hr' := congrArg bar hr
  simp only [NR,map_add,map_sub,map_mul,map_pow,map_neg,map_zero,map_one,map_ofNat,hU,
    zero_mul,zero_add,mul_zero,neg_zero,sub_zero,add_zero,hY,←N_map,hF] at hr'
  have hcV:bar c*bar V^3≠0:=mul_ne_zero hc (pow_ne_zero _ hV)
  have E:bar c*bar V^3*(bar t-1)=0:=by linear_combination -hr'
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hcV)

/-- The original D2 entire prime-power congruence is preserved in the
    post-phase f: the U correction vanishes in that SAME quotient.
    This is a coefficientwise exact statement over any residual ring. -/
theorem D2_phase_coeffs {S:Type*}[CommRing S](rho:R→+*S)
    (U T H r a e r₀ a₀ e₀:R)
    (hU:rho U=0)(hr:rho r=rho r₀)(ha:rho a=rho a₀)(he:rho e=rho e₀):
    rho (T*r)=rho T*rho r₀ ∧ rho (T*a-U*H)=rho T*rho a₀ ∧
      rho (T*e)=rho T*rho e₀ :=by
  simp [map_mul,hr,ha,he,hU]

/-- With sigma=1, the phase unit is forced at D2, and the true original
    determinant after phase is m*e. -/
theorem D2_m_delta (bar:R→+*F)(U V t h r a e:R)
    (hU:bar U=0)(ht:bar t=1)(h2:(2:F)≠0)(he:bar e≠0):
    let T:=1+t
    let H:=-h
    let m:=T^2+U*V*H^2
    bar m≠0 ∧ bar ((T*e)*(T+V*H*a)-(V*H*e)*(T*a-U*H))≠0:=by
  let T:=1+t
  let H:=-h
  let m:=T^2+U*V*H^2
  have hT:bar T=2:=by simp [T,ht,one_add_one_eq_two]
  have hm:bar m≠0:=by
    simp only [m,map_add,map_mul,map_pow,hT,hU,zero_mul,add_zero]
    exact pow_ne_zero _ h2
  have HD:(T*e)*(T+V*H*a)-(V*H*e)*(T*a-U*H)=m*e:=by unfold m;ring
  exact ⟨hm,by rw [HD,map_mul]; exact mul_ne_zero hm he⟩

#print axioms D2_eta_sign
#print axioms D2_phase_coeffs
#print axioms D2_m_delta
end D5D2PhaseExact
