import D5RayIntegralLattice
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
namespace D5RayNormLattice
open Polynomial QuadraticAlgebra D5RayIntegralLattice
def G (A B C a b:ℤ):ℤ:=A*a^2+B*a*b+C*b^2

theorem actual_norm (D A B C a b:ℤ)(hD:D=B^2-4*A*C):
    QuadraticAlgebra.norm (W D A B a b)=(4*A*G A B C a b:ℤ):=by
  simp only [W,QuadraticAlgebra.norm_def,zero_mul,add_zero,G,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,hD,Int.cast_sub]
  ring

theorem actual_algebra_norm (D A B C a b:ℤ)(hD:D=B^2-4*A*C):
    Algebra.norm ℚ (W D A B a b)=(4*A*G A B C a b:ℤ):=by
  rw [Algebra.norm_apply]
  change (DistribSMul.toLinearMap ℚ (E D) (W D A B a b)).det=_
  rw [det_toLinearMap_eq_norm]
  exact actual_norm D A B C a b hD

/-- Square discriminant: exact split-lattice recovery after two
    separately selected prime coordinates within one common box. -/
theorem split_lattice (A B s a b M u v:ℤ):
    ∃ a' b':ℤ,M∣a'-a ∧ M∣b'-b ∧
      2*A*a'+(B+s)*b'=2*A*a+(B+s)*b+4*A*s*M*u ∧
      2*A*a'+(B-s)*b'=2*A*a+(B-s)*b+4*A*s*M*v:=by
  let a':=a+M*((s-B)*u+(s+B)*v)
  let b':=b+2*A*M*(u-v)
  refine ⟨a',b',⟨(s-B)*u+(s+B)*v,?_⟩,⟨2*A*(u-v),?_⟩,?_,?_⟩ <;> dsimp [a',b'] <;> ring

theorem split_norm (A B C s a b:ℤ)(hD:s^2=B^2-4*A*C):
    (2*A*a+(B+s)*b)*(2*A*a+(B-s)*b)=4*A*G A B C a b:=by
  unfold G
  linear_combination -b^2*hD
#print axioms actual_norm
#print axioms actual_algebra_norm
#print axioms split_lattice
#print axioms split_norm
end D5RayNormLattice
