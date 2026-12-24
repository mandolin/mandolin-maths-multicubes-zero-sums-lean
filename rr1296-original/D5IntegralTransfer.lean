import D5SplitFull
namespace D5IntegralTransfer
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility D5QuadraticCubicNorm
variable {R K:Type*}[CommRing R][Nontrivial R][Field K]

/-- Converse of coefficient extraction, valid over the integral base. -/
theorem norm_coeffs_to_quot (d V U c Z r a e g b s:R)
    (h0:V*r^2+U*g^2+2*d*(V*a*e+U*b*s)=c*Z)
    (h1:2*(V*r*a+U*g*b)+d*(V*e^2+U*s^2)= -c)
    (h2:V*a^2+U*b^2+2*(V*r*e+U*g*s)=0):
    AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
  rw [mk_quad_square,mk_quad_square]
  change AdjoinRoot.mk (cubicP d) (C V)*_+AdjoinRoot.mk (cubicP d) (C U)*_=
    AdjoinRoot.mk (cubicP d) (C c)*(AdjoinRoot.mk (cubicP d) (C Z)-AdjoinRoot.mk (cubicP d) X)
  simp only [←map_mul,←map_add,←map_sub]
  congr 1
  have hL: C V*quad (r^2+2*d*a*e) (2*r*a+d*e^2) (a^2+2*r*e)+
      C U*quad (g^2+2*d*b*s) (2*g*b+d*s^2) (b^2+2*g*s)=
      quad (V*r^2+U*g^2+2*d*(V*a*e+U*b*s))
      (2*(V*r*a+U*g*b)+d*(V*e^2+U*s^2)) (V*a^2+U*b^2+2*(V*r*e+U*g*s)):=by
    simp only [quad,map_mul,map_sub,map_add,map_pow,map_ofNat]
    ring
  rw [hL,h0,h1,h2]
  simp only [quad,map_mul,map_neg,map_zero,zero_mul,add_zero]
  ring

/-- Transfer exact field equality back to the actual integral cubic
    quotient using coefficient injectivity, not a hidden field norm. -/
theorem lift_norm_integral (i:R→+*K)(hi:Function.Injective i)(d V U c Z r a e g b s:R)
    (h:AdjoinRoot.of (cubicP (i d)) (i V)*(AdjoinRoot.mk (cubicP (i d)) (quad (i r) (i a) (i e)))^2+
      AdjoinRoot.of (cubicP (i d)) (i U)*(AdjoinRoot.mk (cubicP (i d)) (quad (i g) (i b) (i s)))^2=
      AdjoinRoot.of (cubicP (i d)) (i c)*(AdjoinRoot.of (cubicP (i d)) (i Z)-AdjoinRoot.root (cubicP (i d)))):
    AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
  obtain ⟨h0,h1,h2⟩:=actual_norm_coeffs _ _ _ _ _ _ _ _ _ _ _ h
  apply norm_coeffs_to_quot
  · apply hi
    simpa only [map_add,map_mul,map_pow,map_ofNat] using h0
  · apply hi
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_neg] using h1
  · apply hi
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero] using h2

/-- Exact split-field cubic determinant descends to both coefficients
    of the actual original quadratic algebra. -/
theorem lift_cubic_phase_integral (i:R→+*K)(hi:Function.Injective i)(d U V c X Y r a e g b s T H:R)
    (h:let Q:=QuadraticAlgebra K (-(i U)*(i V)) 0
      N (QuadraticAlgebra.C (i d):Q) ⟨(i V)*(i r),i g⟩ ⟨(i V)*(i a),i b⟩ ⟨(i V)*(i e),i s⟩=
        (QuadraticAlgebra.C ((i c)*(i V)):Q)*⟨(i V)*(i Y),i X⟩*⟨i T,i H⟩):
    let Q:=QuadraticAlgebra R (-U*V) 0
    N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩=
      (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨T,H⟩:=by
  rw [actual_N_Q] at h ⊢
  have hr:=congrArg QuadraticAlgebra.re h
  have hi':=congrArg QuadraticAlgebra.im h
  simp only [re_mul,im_mul,re_C,im_C] at hr hi'
  ext
  · simp only [re_mul,im_mul,re_C,im_C]
    apply hi
    simpa only [NR,NI,N,map_add,map_mul,map_pow,map_sub,map_neg,map_zero,map_ofNat] using hr
  · simp only [re_mul,im_mul,re_C,im_C]
    apply hi
    simpa only [NR,NI,N,map_add,map_mul,map_pow,map_sub,map_neg,map_zero,map_ofNat] using hi'

/-- Division by an actual integral unit, and its field embedding. -/
noncomputable def divUnit (a b:R)(hb:IsUnit b):R:=a*((hb.unit⁻¹:Rˣ):R)

theorem map_divUnit (i:R→+*K)(a b:R)(hb:IsUnit b):
    i (divUnit a b hb)=i a/i b:=by
  have H:i b≠0:=isUnit_iff_ne_zero.mp (hb.map i)
  apply (eq_div_iff H).2
  rw [divUnit,map_mul,mul_assoc,←map_mul]
  have HH:((hb.unit⁻¹:Rˣ):R)*b=1:=by
    calc
      _=((hb.unit⁻¹:Rˣ):R)*(hb.unit:R):=congrArg (fun x:R=>((hb.unit⁻¹:Rˣ):R)*x) hb.unit_spec.symm
      _=1:=Units.inv_mul _
  rw [HH,map_one,mul_one]

#print axioms norm_coeffs_to_quot
#print axioms lift_norm_integral
#print axioms lift_cubic_phase_integral
#print axioms map_divUnit
end D5IntegralTransfer
