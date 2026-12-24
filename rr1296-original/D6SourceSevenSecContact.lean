import D6SourceSevenMacro
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
lemma cube_shift (A Y:Fin 5→R)(l e:R):
 cube (fun j=>l*A j+e*Y j)=l^3*cube A+3*l*l*e*secR A Y+3*l*e*e*secQ A Y+e^3*cube Y:=by
 unfold cube secR secQ
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 ring
lemma sec_shift (A Y:Fin 5→R)(l e:R)(hA:cube A=0)(j:Fin 5):
 sec A (fun k=>l*A k+e*Y k) j= -l*e*secR A Y*A j+e^2*secR A Y*Y j-e^2*secQ A Y*A j:=by
 unfold sec secR secQ cube at *
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at *
 linear_combination (l*e*Y j)*hA
-- Direct ring identity, with the cube relation expressed as its already cancelled coefficient.
lemma contact_identity (A Y:Fin 5→R)(l e:R)(hA:cube A=0)
 (h:3*l*l*secR A Y+3*l*e*secQ A Y+e*e*cube Y=0)(j:Fin 5):
 3*l*l*sec A (fun k=>l*A k+e*Y k) j=e^3*(l*cube Y*A j-3*l*secQ A Y*Y j-e*cube Y*Y j):=by
 rw [sec_shift A Y l e hA j]
 linear_combination (-l*e*A j+e^2*Y j)*h
theorem sec_contact_X3 [IsDomain R][CharZero R](A Y:Fin 5→R[X])(l:R[X])
 (hA:cube A=0)(hW:cube (fun j=>l*A j+X*Y j)=0)(hl:l.coeff 0≠0)(j:Fin 5):
 X^3∣sec A (fun k=>l*A k+X*Y k) j:=by
 have he:X*(3*l*l*secR A Y+3*l*X*secQ A Y+X*X*cube Y)=0:=by
   rw [cube_shift,hA] at hW
   linear_combination hW
 have h:3*l*l*secR A Y+3*l*X*secQ A Y+X*X*cube Y=0:=(mul_eq_zero.mp he).resolve_left X_ne_zero
 have hh:=contact_identity A Y l X hA h j
 have hd:X^3∣(3*l*l)*sec A (fun k=>l*A k+X*Y k) j:=⟨_,hh⟩
 have hn:¬X∣3*l*l:=by
   intro hdiv
   have hz: (3*l*l).coeff 0=0:=(Polynomial.X_dvd_iff).1 hdiv
   rw [Polynomial.coeff_zero_eq_eval_zero,eval_mul,eval_mul] at hz
   have hl0:l.eval 0≠0:=by simpa only [←Polynomial.coeff_zero_eq_eval_zero] using hl
   have h3:(3:R)≠0:=by norm_num
   exact (mul_ne_zero (mul_ne_zero h3 hl0) hl0) (by simpa using hz)
 exact (Polynomial.prime_X : Prime (X:R[X])).pow_dvd_of_dvd_mul_left 3 hn hd
#print axioms sec_contact_X3
end AtlasD6SevenActual


