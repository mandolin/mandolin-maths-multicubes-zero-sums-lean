import D6SourceSevenFacesSeed
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
def N_h0 (rho b s z k l:R):R:=3*(b-s*(rho*l)-(2*rho*k)*z)
def N_t1 (u V da b de s z g h0:R):R:=
 (12*(2*b)^2*V+24*(2*b)*g+24*g*(4*s)*V-16*h0*h0*V-3*(4*s)^2*V^3)*u+3*V*(da+V*de)
noncomputable def N_E (u rho da b de s dh z g i j k l:R):R[X]:=
 let V:=rho*l
 let h0:=N_h0 rho b s z k l
 let t1:=N_t1 u V da b de s z g h0
 let U:=C (96*V*V*z*u)*X
 let a:=C (4*V*z)+X*C (2*da)
 let e:=C (-4*z)+X*C (4*de)
 let T:=C (3*V*V*z)+X*C t1
 let h:=C h0+X*C dh
 let B:=C (2*b)
 let S:=C (4*s)
 let VP:=C V
 let d:= -U^3-VP^3
 let m:=T*T+U*VP*h*h
 let L:=faceL U VP d m e S
 let P:=faceP U VP a B
 e*L+12*a*P-24*U*(e*B-S*a)*C g
lemma coeff_one_deriv (P:R[X]):P.coeff 1=P.derivative.eval 0:=by
 rw [←Polynomial.coeff_zero_eq_eval_zero,coeff_derivative]
 simp
theorem N_E_zero_coeff (u rho da b de s dh z g i j k l:R):
 (N_E u rho da b de s dh z g i j k l).coeff 0=0:=by
 rw [Polynomial.coeff_zero_eq_eval_zero]
 simp [N_E,N_h0,N_t1,faceL,faceP]
 ring
theorem N_E_one_coeff (u rho da b de s dh z g i j k l:R):
 (N_E u rho da b de s dh z g i j k l).coeff 1=0:=by
 rw [coeff_one_deriv]
 simp [N_E,N_h0,N_t1,faceL,faceP,derivative_mul,derivative_pow]
 ring
theorem N_E_X2_dvd (u rho da b de s dh z g i j k l:R):
 X^2 ∣ N_E u rho da b de s dh z g i j k l:=by
 rw [Polynomial.X_pow_dvd_iff]
 intro n hn
 have h:n=0∨n=1:=by omega
 rcases h with rfl|rfl
 · exact N_E_zero_coeff _ _ _ _ _ _ _ _ _ _ _ _ _
 · exact N_E_one_coeff _ _ _ _ _ _ _ _ _ _ _ _ _
#print axioms N_E_X2_dvd
end AtlasD6SevenActual




