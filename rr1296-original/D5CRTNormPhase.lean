import D5CubicCRTNorm
namespace D5CRTNormPhase
open QuadraticAlgebra D5NormDivisibility D5CubicCRTNorm
variable {R:Type*}[CommRing R]

def N2 (α x y:R):R:=x^2-α*x*y+α^2*y^2

theorem N2_mul (α x y z w:R):
    N2 α x y*N2 α z w=
      N2 α (x*z-α^2*y*w) (x*w+y*z-α*y*w):=by unfold N2;ring

theorem N2_star (A α:R)(x y:QuadraticAlgebra R (-A) 0):
    star (N2 (QuadraticAlgebra.C α) x y)=
      N2 (QuadraticAlgebra.C α) (star x) (star y):=by
  simp [N2,star_sub,star_add,star_mul,star_pow,QuadraticAlgebra.star_mk,QuadraticAlgebra.C]
  ring

/-- Complement determinant has exact quadratic norm C²Q(Z). -/
theorem comp_phase_norm (A α C0 Z r a s b:R)
    (h0:r^2-α^2*a^2+A*(s^2-α^2*b^2)=C0*Z)
    (h1:2*r*a-α*a^2+A*(2*s*b-α*b^2)= -C0):
    let Q:=QuadraticAlgebra R (-A) 0
    let x:Q:=⟨r,s⟩
    let y:Q:=⟨a,b⟩
    QuadraticAlgebra.norm (N2 (QuadraticAlgebra.C α) x y)=C0^2*(Z^2+α*Z+α^2):=by
  dsimp only
  rw [QuadraticAlgebra.norm_def]
  simp only [N2,pow_two,re_mul,im_mul,re_add,im_add,re_sub,im_sub,re_C,im_C,
    zero_mul,mul_zero,zero_add,add_zero]
  let L:=r^2-α^2*a^2+A*(s^2-α^2*b^2)
  let M:=2*r*a-α*a^2+A*(2*s*b-α*b^2)
  calc
    _=L^2-α*L*M+α^2*M^2:=by unfold L M;ring
    _=_:=by rw [show L=C0*Z from h0,show M= -C0 from h1];ring

#print axioms N2_mul
#print axioms N2_star
#print axioms comp_phase_norm
end D5CRTNormPhase
