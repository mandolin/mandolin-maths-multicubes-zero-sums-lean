import D5ActualSmallPrimes
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
namespace D5RayIntegralLattice
open Polynomial QuadraticAlgebra
abbrev E (D:ℤ):=QuadraticAlgebra ℚ (D:ℚ) 0

/-- The actual integral ring element's two trace coordinates are
    integers. Works also for split quadratic algebra. -/
theorem integral_trace (D:ℤ)(w:E D)(hw:IsIntegral ℤ w):
    ∃ n:ℤ,(n:ℚ)=QuadraticAlgebra.trace w:=by
  have H: IsIntegral ℤ (star w):=map_isIntegral_int (starRingEnd (E D)) hw
  have HH:IsIntegral ℤ (algebraMap ℚ (E D) (QuadraticAlgebra.trace w)):=by
    rw [algebraMap_trace_eq_add_star];exact hw.add H
  have Hq:IsIntegral ℤ (QuadraticAlgebra.trace w):=
    (isIntegral_algebraMap_iff (algebraMap ℚ (E D)).injective).1 HH
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨n,hn⟩:=IsIntegrallyClosed.algebraMap_eq_of_integral Hq
  exact ⟨n,hn⟩

def root (D:ℤ):E D:=⟨0,1⟩
theorem root_integral (D:ℤ):IsIntegral ℤ (root D):=by
  refine ⟨(X:Polynomial ℤ)^2-C D,monic_X_pow_sub_C _ (by decide),?_⟩
  simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  ext <;> simp [root,pow_two,re_mul,im_mul,re_intCast,im_intCast]

theorem integral_coordinates (D:ℤ)(w:E D)(hw:IsIntegral ℤ w):
    ∃ n m:ℤ,(n:ℚ)=2*w.re ∧ (m:ℚ)=2*(D:ℚ)*w.im:=by
  obtain ⟨n,hn⟩:=integral_trace D w hw
  obtain ⟨m,hm⟩:=integral_trace D (w*root D) (hw.mul (root_integral D))
  refine ⟨n,m,?_,?_⟩
  · simpa [QuadraticAlgebra.trace_def] using hn
  · simp only [QuadraticAlgebra.trace_def,root,re_mul,im_mul,mul_zero,mul_one,zero_mul,add_zero,zero_add] at hm
    simpa [mul_assoc] using hm

def W (D A B a b:ℤ):E D:=⟨(2:ℚ)*A*a+B*b,b⟩

/-- Actual §40 ray-lattice congruence: a single integer modulus
    divisible by 4 A Δ times the requested local-box modulus suffices.
    No maximal-order basis denominator guess is needed. -/
theorem ray_lattice (D A B a b M:ℤ)(w:E D)(hw:IsIntegral ℤ w):
    ∃ a' b':ℤ,M∣a'-a ∧ M∣b'-b ∧
      W D A B a' b'=W D A B a b+(algebraMap ℤ (E D) (4*A*D*M))*w:=by
  obtain ⟨n,m,hn,hm⟩:=integral_coordinates D w hw
  let a':=a+M*(D*n-B*m)
  let b':=b+M*(2*A*m)
  refine ⟨a',b',⟨D*n-B*m,by unfold a';ring⟩,⟨2*A*m,by unfold b';ring⟩,?_⟩
  have EC:algebraMap ℤ (E D) (4*A*D*M)=((4*A*D*M:ℤ):E D):=rfl
  rw [EC]
  ext
  · simp only [W,re_add,re_mul,re_intCast,im_intCast,mul_zero,add_zero,map_intCast]
    simp only [a',b',Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
    rw [hn,hm];ring
  · simp only [W,im_add,im_mul,re_intCast,im_intCast,zero_mul,mul_zero,add_zero,map_intCast]
    simp only [a',b',Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
    rw [hm];ring
#print axioms integral_trace
#print axioms root_integral
#print axioms integral_coordinates
#print axioms ray_lattice
end D5RayIntegralLattice
