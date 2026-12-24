import RR1296D3ActualOriginInfinityBlocks
namespace RR1296D3ActualWeierstrassGeometry
open Polynomial Multicubes RR1296D3QuarticJets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def center (u i : K) : K := u^2*i/2
noncomputable def weierD (u i : K) (g : Nat) : Polynomial K :=
  if g=2 then X^2-C (center u i ^2) else X^2+C (center u i)*X+C (center u i ^2)
theorem center_sixth (u i : K) (hu : u^3=2) (hi : i^2= -1) :
    center u i ^6=(-1/4:K) := by
  have hu6 : u^6=4 := by calc
    _=(u^3)^2 := by ring
    _=4 := by rw [hu]; norm_num
  have hi6 : i^6= -1 := by calc
    _=(i^2)^3 := by ring
    _= -1 := by rw [hi]; norm_num
  unfold center
  rw [div_pow,mul_pow,←pow_mul]
  norm_num
  rw [show u^12=(u^6)^2 by ring,hu6,hi6]
  norm_num
theorem weier_root_sixth (u i w : K) (g : Nat) (hu : u^3=2) (hi : i^2= -1)
    (hw : (weierD u i g).eval w=0) : w^6=(-1/4:K) := by
  have H := center_sixth u i hu hi
  by_cases hg : g=2
  · simp [weierD,hg] at hw
    calc w^6=(w^2)^3 := by ring
         _=(center u i)^6 := by rw [sub_eq_zero.mp hw]; ring
         _= _ := H
  · simp [weierD,hg] at hw
    have h : w^3=(center u i)^3 := by
      apply sub_eq_zero.mp
      calc _ = (w-center u i)*(w^2+center u i*w+center u i^2) := by ring
           _ = 0 := by rw [hw,mul_zero]
    calc w^6=(w^3)^2 := by ring
         _=(center u i)^6 := by rw [h]; ring
         _= _ := H
theorem actual_weier_point (u i w s : K) (g : Nat) (hu : u^3=2) (hi : i^2= -1)
    (hw : (weierD u i g).eval w=0) (hs : s^3=2*w^3) :
    4*(s*w)^3=s^6-1 ∧ s*w≠0 := by
  have H := weier_root_sixth u i w g hu hi hw
  have hS : s^6= -1 := by
    calc _=(s^3)^2 := by ring
         _=4*w^6 := by rw [hs]; ring
         _= -1 := by rw [H]; norm_num
  have hz : (s*w)^3= -1/2 := by rw [mul_pow,hs,show 2*w^3*w^3=2*w^6 by ring,H]; norm_num
  refine ⟨by rw [hz,hS]; norm_num,?_⟩
  intro e; rw [e] at hz; norm_num at hz
theorem actual_monomial_reduce (s w : K) (a b : Nat) (hs : s^3=2*w^3) :
    s^a*(s*w)^b = s^((a+b)%3)*2^((a+b)/3)*w^(3*((a+b)/3)+b) := by
  have H : a+b=(a+b)%3+3*((a+b)/3) := by omega
  calc
    _ = s^(a+b)*w^b := by rw [mul_pow,pow_add]; ring
    _ = s^((a+b)%3+3*((a+b)/3))*w^b := by rw [←H]
    _ = _ := by rw [pow_add,pow_mul,hs,mul_pow,←pow_mul,pow_add]; ring
#print axioms actual_weier_point
#print axioms actual_monomial_reduce
end RR1296D3ActualWeierstrassGeometry

