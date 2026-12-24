import D5PhaseIntegral
import Mathlib.Algebra.QuadraticAlgebra.Basic
namespace D5QuadraticCubicNorm
open Matrix QuadraticAlgebra D5NormDivisibility
variable {R:Type*}[CommRing R]

/-- The same actual regular multiplication matrix over an arbitrary
    commutative ring, including split/nonreduced quadratic algebras. -/
def mat (d a b c:R):Matrix (Fin 3) (Fin 3) R :=
  fun i j=>(![![a,d*c,d*b],![b,a,d*c],![c,b,a]] i) j

theorem det_N (d a b c:R):(mat d a b c).det=N d a b c:=by
  rw [det_fin_three]
  simp [mat,N]
  ring

theorem mat_mul (d a b c x y z:R):
    mat d a b c*mat d x y z=
      mat d (a*x+d*(b*z+c*y)) (a*y+b*x+d*c*z) (a*z+b*y+c*x):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem N_mul (d a b c x y z:R):
    N d a b c*N d x y z=
      N d (a*x+d*(b*z+c*y)) (a*y+b*x+d*c*z) (a*z+b*y+c*x):=by
  rw [←det_N,←det_N,←det_mul,mat_mul,det_N]

theorem N_map {S:Type*}[CommRing S](f:R→+*S)(d a b c:R):
    N (f d) (f a) (f b) (f c)=f (N d a b c):=by
  simp only [N,map_sub,map_add,map_mul,map_pow,map_ofNat]

/-- Real and imaginary coordinates of the normalized numerator in
    the actual quadratic algebra. -/
theorem actual_N_Q (U V d r a e g b s:R) :
    N (QuadraticAlgebra.C d : QuadraticAlgebra R (-U*V) 0)
      ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
      ⟨V^2*NR U V d r a e g b s,V*NI U V d r a e g b s⟩ :=by
  ext <;>
    simp [N,NR,NI,pow_succ,re_mul,im_mul,re_add,im_add,re_sub,im_sub,
      re_ofNat,im_ofNat,re_one,im_one] <;> ring

#print axioms det_N
#print axioms mat_mul
#print axioms N_mul
#print axioms N_map
#print axioms actual_N_Q
end D5QuadraticCubicNorm
