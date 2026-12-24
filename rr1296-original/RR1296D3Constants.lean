
import RR1296D3QuarticJets
namespace RR1296D3Constants
open RR1296D3Bridge Polynomial
private def d {K : Type*} [Field K] (u t : K) : K :=
  t^4+(u+u^2)*t^3+(2+u+u^2/2)*t^2+(1+u+u^2/2)*t+u^2/2
private def z {K : Type*} [Field K] (u t : K) : K :=
  -1-u/2-u^2/2+(-2-3*u/2-u^2)*t+(-1-3*u/2-u^2)*t^2+(-1-u^2/2)*t^3
private theorem baseCurve {K : Type*} [Field K] [CharZero K] (u t : K)
    (hu : u^3=2) (hd : d u t=0) : 4*(z u t)^3=t^6-1 := by
  unfold d at hd
  unfold z
  linear_combination (-6*u^2*t^5 - 21*u^2*t^4 - 51*u^2*t^3 - 66*u^2*t^2 - 45*u^2*t - 15*u^2 - 6*u*t^5 - 30*u*t^4 - 63*u*t^3 - 81*u*t^2 - 57*u*t - 18*u - 6*t^5 - 36*t^4 - 84*t^3 - 102*t^2 - 72*t - 24) * hd + (-u^3*t^9/2 - 3*u^3*t^8 - 9*u^3*t^7 - 35*u^3*t^6/2 - 24*u^3*t^5 - 24*u^3*t^4 - 35*u^3*t^3/2 - 9*u^3*t^2 - 3*u^3*t - u^3/2 - 9*u^2*t^8/2 - 45*u^2*t^7/2 - 111*u^2*t^6/2 - 87*u^2*t^5 - 93*u^2*t^4 - 69*u^2*t^3 - 69*u^2*t^2/2 - 21*u^2*t/2 - 3*u^2/2 - 3*u*t^9 - 9*u*t^8 - 63*u*t^7/2 - 141*u*t^6/2 - 225*u*t^5/2 - 255*u*t^4/2 - 177*u*t^3/2 - 63*u*t^2/2 + 3*u - t^9 - 12*t^8 - 30*t^7 - 115*t^6/2 - 90*t^5 - 102*t^4 - 77*t^3 - 30*t^2 + 3/2) * hu
private theorem baseNonzero {K : Type*} [Field K] [CharZero K] (u t : K)
    (hu : u^3=2) (hd : d u t=0) : z u t ≠ 0 := by
  have e : (-u^2*t^3 - 2*u^2*t^2 - 3*u^2*t - u^2 - u*t^3 - 3*u*t^2 - 3*u*t - 2*u - 2*t^3 - 4*t^2 - 5*t - 2) * z u t = 1 := by
    unfold d at hd
    unfold z
    linear_combination (2*u^2*t^2 + 7*u^2*t/2 + 4*u^2 + 2*u*t^2 + 4*u*t + 4*u + 3*t^2 + 6*t + 6) * hd + (u*t^6/2 - 3*u*t^3/4 + u*t^2/4 - 5*u*t/4 - 3*u/2 + t^6/2 - t^4/2 - t^3 + t^2 - 3*t/2 - 1/2) * hu
  intro h
  rw [h,mul_zero] at e
  exact zero_ne_one e
theorem actual_quartic_signed_eval {K : Type*} [Field K] (u a : K) (g : Nat)
    (m : K) (hm : m = if g = 6 then 1 else -1) :
    (quarticD u g).eval a = d u (m*a) ∧ (quarticZ u g).eval a = z u (m*a) := by
  subst m
  by_cases h : g=6
  · simp [quarticD,quarticZ,d,z,h]
  · constructor <;> simp [quarticD,quarticZ,d,z,h] <;> ring
theorem actual_quartic_constants {K : Type*} [Field K] [CharZero K] (u a : K) (g : Nat)
    (hu : u^3=2) (ha : a ∈ (quarticD u g).roots) :
    4*((quarticZ u g).eval a)^3 = a^6-1 ∧ (quarticZ u g).eval a ≠ 0 := by
  let m : K := if g = 6 then 1 else -1
  obtain ⟨hD,hZ⟩ := actual_quartic_signed_eval u a g m rfl
  have hd : d u (m*a) = 0 := hD.symm.trans (Polynomial.isRoot_of_mem_roots ha)
  have hm : (m*a)^6 = a^6 := by
    by_cases h : g=6 <;> simp [m,h] <;> ring
  rw [hZ, ← hm]
  exact ⟨baseCurve u (m*a) hu hd, baseNonzero u (m*a) hu hd⟩
end RR1296D3Constants
#print axioms RR1296D3Constants.actual_quartic_signed_eval
#print axioms RR1296D3Constants.actual_quartic_constants


