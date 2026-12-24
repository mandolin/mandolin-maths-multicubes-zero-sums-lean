import D5PadicDZeroSplit
namespace D5Hilbert90Scalar
open QuadraticAlgebra
variable {R:Type*}[CommRing R]

/-- Uniform Hilbert-90 numerator using only a base scalar t. This
    works for any involutive quadratic algebra, including split factors. -/
def candidate (A:R)(u:QuadraticAlgebra R (-A) 0)(t:R):
    QuadraticAlgebra R (-A) 0:=⟨1+u.re+A*u.im*t,u.im+(1-u.re)*t⟩

theorem candidate_relation (A:R)(u:QuadraticAlgebra R (-A) 0)(t:R)
    (hu:u.re^2+A*u.im^2=1):
    candidate A u t=u*star (candidate A u t):=by
  ext <;> simp only [candidate,re_mul,im_mul,re_star,im_star,zero_mul,mul_zero,add_zero]
  · linear_combination -hu
  · linear_combination -t*hu

theorem candidate_norm (A:R)(u:QuadraticAlgebra R (-A) 0)(t:R)
    (hu:u.re^2+A*u.im^2=1):
    QuadraticAlgebra.norm (candidate A u t)=
      2*(1+u.re)+4*A*u.im*t+2*A*(1-u.re)*t^2:=by
  simp only [QuadraticAlgebra.norm_def,candidate]
  linear_combination (1+A*t^2)*hu

variable {K:Type*}[Field K]

/-- Each specialized quadratic norm polynomial has degree <=2 and
    cannot vanish identically. Applies at all 3 cubic roots. -/
noncomputable def normPoly (A a b:K):Polynomial K:=
  Polynomial.C (2*(1+a))+Polynomial.C (4*A*b)*Polynomial.X+Polynomial.C (2*A*(1-a))*Polynomial.X^2

theorem normPoly_nonzero (A a b:K)(hA:A≠0)(h2:(2:K)≠0):normPoly A a b≠0:=by
  intro h
  have h0:=congrArg (fun f:Polynomial K=>f.coeff 0) h
  have h2c:=congrArg (fun f:Polynomial K=>f.coeff 2) h
  simp only [normPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,Polynomial.coeff_zero] at h0 h2c
  norm_num at h0 h2c
  have H0:1+a=0:=h0.resolve_left h2
  have H2:1-a=0:=h2c.resolve_left (fun h=>h.elim h2 hA)
  apply h2
  linear_combination H0+H2

theorem normPoly_eval (A a b t:K):
    (normPoly A a b).eval t=2*(1+a)+4*A*b*t+2*A*(1-a)*t^2:=by simp [normPoly]

#print axioms candidate_relation
#print axioms candidate_norm
#print axioms normPoly_nonzero
#print axioms normPoly_eval
end D5Hilbert90Scalar
