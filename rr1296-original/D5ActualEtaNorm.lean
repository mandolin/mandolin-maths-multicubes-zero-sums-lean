import D5QuadraticCubicNorm
namespace D5ActualEtaNorm
open D5NormDivisibility D5QuadraticCubicNorm QuadraticAlgebra
variable {R:Type*}[CommRing R]

theorem star_N (k d:R)(x y z:QuadraticAlgebra R k 0):
    star (N (QuadraticAlgebra.C d) x y z)=
      N (QuadraticAlgebra.C d) (star x) (star y) (star z):=by
  simp [N,star_mul,star_add,star_sub,star_pow,QuadraticAlgebra.star_mk,QuadraticAlgebra.C]
  ring

/-- The true coefficient norm equations are precisely the three
    components of the multiplication of w with its conjugate. -/
theorem norm_product_coeffs (U V d c Z r a e g b s:R)
    (h0:V*r^2+U*g^2+2*d*(V*a*e+U*b*s)=c*Z)
    (h1:2*(V*r*a+U*g*b)+d*(V*e^2+U*s^2)= -c)
    (h2:V*a^2+U*b^2+2*(V*r*e+U*g*s)=0):
    let D:QuadraticAlgebra R (-U*V) 0:=QuadraticAlgebra.C d
    let w0:QuadraticAlgebra R (-U*V) 0:=⟨V*r,g⟩
    let w1:QuadraticAlgebra R (-U*V) 0:=⟨V*a,b⟩
    let w2:QuadraticAlgebra R (-U*V) 0:=⟨V*e,s⟩
    w0*star w0+D*(w1*star w2+w2*star w1)=QuadraticAlgebra.C (V*c*Z) ∧
    w0*star w1+w1*star w0+D*w2*star w2=QuadraticAlgebra.C (-V*c) ∧
    w0*star w2+w1*star w1+w2*star w0=0 :=by
  dsimp
  refine ⟨?_,?_,?_⟩
  · ext <;> simp [re_star,im_star,re_mul,im_mul,re_add,im_add] <;>
      try ring <;> linear_combination V*h0
  · ext <;> simp [re_star,im_star,re_mul,im_mul,re_add,im_add] <;>
      try ring <;> linear_combination V*h1
  · ext <;> simp [re_star,im_star,re_mul,im_mul,re_add,im_add] <;>
      try ring <;> linear_combination V*h2

/-- Regular determinant norm is multiplicative over the actual
    quadratic ring, so no assumption that j generates a field. -/
theorem actual_normalized_norm [IsDomain R]
    (U V d c Z X Y r a e g b s:R)(hV:V≠0)
    (h0:V*r^2+U*g^2+2*d*(V*a*e+U*b*s)=c*Z)
    (h1:2*(V*r*a+U*g*b)+d*(V*e^2+U*s^2)= -c)
    (h2:V*a^2+U*b^2+2*(V*r*e+U*g*s)=0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d)):
    (V*NR U V d r a e g b s)^2+U*V*(NI U V d r a e g b s)^2=
      c^2*((V*Y)^2+U*V*X^2):=by
  let Q:=QuadraticAlgebra R (-U*V) 0
  let D:Q:=QuadraticAlgebra.C d
  let w0:Q:=⟨V*r,g⟩
  let w1:Q:=⟨V*a,b⟩
  let w2:Q:=⟨V*e,s⟩
  obtain ⟨H0,H1,H2⟩:=norm_product_coeffs U V d c Z r a e g b s h0 h1 h2
  change w0*star w0+D*(w1*star w2+w2*star w1)=_ at H0
  change w0*star w1+w1*star w0+D*w2*star w2=_ at H1
  change w0*star w2+w1*star w1+w2*star w0=0 at H2
  have Hprod:N D w0 w1 w2*star (N D w0 w1 w2)=
      N D (QuadraticAlgebra.C (V*c*Z)) (QuadraticAlgebra.C (-V*c)) 0:=by
    rw [show star (N D w0 w1 w2)=N D (star w0) (star w1) (star w2) from star_N _ _ _ _ _,
      N_mul,H0,H1,H2]
  have Hnorm:N D w0 w1 w2=⟨V^2*NR U V d r a e g b s,V*NI U V d r a e g b s⟩ :=
    actual_N_Q U V d r a e g b s
  rw [Hnorm] at Hprod
  have Hscalar:N D (QuadraticAlgebra.C (V*c*Z)) (QuadraticAlgebra.C (-V*c)) 0 =
      (algebraMap R Q) (N d (V*c*Z) (-V*c) 0) := by
    change N ((algebraMap R Q) d) ((algebraMap R Q) (V*c*Z)) ((algebraMap R Q) (-V*c)) 0 = _
    simpa only [map_zero] using N_map (algebraMap R Q) d (V*c*Z) (-V*c) 0
  rw [Hscalar,←QuadraticAlgebra.algebraMap_norm_eq_mul_star] at Hprod
  have H:=QuadraticAlgebra.algebraMap_injective Hprod
  simp only [QuadraticAlgebra.norm_def,N] at H
  change (V^2*NR U V d r a e g b s)*(V^2*NR U V d r a e g b s)+
      0*(V^2*NR U V d r a e g b s)*(V*NI U V d r a e g b s)-
      (-U*V)*(V*NI U V d r a e g b s)*(V*NI U V d r a e g b s)=_ at H
  have Hfinal: V^2*((V*NR U V d r a e g b s)^2+U*V*(NI U V d r a e g b s)^2-
      c^2*((V*Y)^2+U*V*X^2))=0:=by
    linear_combination H-c^2*V^3*hC
  exact sub_eq_zero.mp ((mul_eq_zero.mp Hfinal).resolve_left (pow_ne_zero _ hV))

#print axioms star_N
#print axioms norm_product_coeffs
#print axioms actual_normalized_norm
end D5ActualEtaNorm
