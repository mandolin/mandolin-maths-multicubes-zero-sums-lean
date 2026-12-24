import D6SourceCoefficientPhysicalSremBank
import Mathlib.Algebra.Polynomial.OfFn
set_option linter.all false
namespace D6SharedReciprocal
open Polynomial
variable {R:Type*}[CommRing R]
noncomputable def tr (n:Nat)(p:Polynomial R):Polynomial R:=p %ₘ (X^n)
theorem trunc_diff (n:Nat)(p:Polynomial R):(X:Polynomial R)^n ∣ p-tr n p:=by
 unfold tr
 rw [modByMonic_eq_sub_mul_div]
 refine ⟨p /ₘ X^n,?_⟩
 ring
theorem trunc_coeff (n:Nat)(p:Polynomial R)(i:Nat)(hi:i<n):(tr n p).coeff i=p.coeff i:=by
 have h:= (X_pow_dvd_iff.mp (trunc_diff n p)) i hi
 simp only [coeff_sub,sub_eq_zero] at h
 exact h.symm
noncomputable def inverse (E:Polynomial R):Nat→Polynomial R
 | 0=>1
 | k+1=>let h:=inverse E k;tr (2^(k+1)) (h*(2-E*h))
theorem inverse_error (E:Polynomial R)(h0:E.coeff 0=1)(k:Nat):
 (X:Polynomial R)^(2^k) ∣ (1-E*inverse E k):=by
 induction k with
 | zero=>
   rw [X_pow_dvd_iff]
   intro i hi
   have : i=0:=by omega
   subst i
   simp [inverse,h0]
 | succ k ih=>
   let h:=inverse E k
   let p:=h*(2-E*h)
   have hs:(X:Polynomial R)^(2^(k+1))∣(1-E*h)^2:=by
     rw [pow_succ,pow_mul]
     exact pow_dvd_pow_of_dvd ih 2
   have hd: (X:Polynomial R)^(2^(k+1)) ∣ p-tr (2^(k+1)) p:=trunc_diff _ _
   have he:(X:Polynomial R)^(2^(k+1))∣ E*(p-tr (2^(k+1)) p):=dvd_mul_of_dvd_right hd E
   have heq:1-E*tr (2^(k+1)) p=(1-E*h)^2+E*(p-tr (2^(k+1)) p):=by unfold p;ring
   change (X:Polynomial R)^(2^(k+1))∣1-E*tr (2^(k+1)) p
   rw [heq]
   exact dvd_add hs he
theorem inverse_error80 (E:Polynomial R)(h0:E.coeff 0=1):
 (X:Polynomial R)^80∣1-E*inverse E 7:=by
 exact dvd_trans (pow_dvd_pow _ (by decide : 80≤2^7)) (inverse_error E h0 7)
noncomputable def quotient80 (N E:Polynomial R):Polynomial R:=tr 80 (N*inverse E 7)
theorem quotient80_error (N E:Polynomial R)(h0:E.coeff 0=1):
 (X:Polynomial R)^80 ∣ N-quotient80 N E*E:=by
 let h:=inverse E 7
 have h1: (X:Polynomial R)^80∣N*(1-E*h):=dvd_mul_of_dvd_right (inverse_error80 E h0) N
 have h2: (X:Polynomial R)^80∣(N*h-tr 80 (N*h))*E:=dvd_mul_of_dvd_left (trunc_diff 80 (N*h)) E
 have heq:N-tr 80 (N*h)*E=N*(1-E*h)+(N*h-tr 80 (N*h))*E:=by ring
 change (X:Polynomial R)^80∣N-tr 80 (N*h)*E
 rw [heq]
 exact dvd_add h1 h2
theorem quotient80_coeff_mul (N E:Polynomial R)(h0:E.coeff 0=1)(i:Nat)(hi:i<80):
 ((quotient80 N E)*E).coeff i=N.coeff i:=by
 have h:= (X_pow_dvd_iff.mp (quotient80_error N E h0)) i hi
 simp only [coeff_sub,sub_eq_zero] at h
 exact h.symm
#print axioms trunc_coeff
#print axioms inverse_error
#print axioms quotient80_coeff_mul
end D6SharedReciprocal
