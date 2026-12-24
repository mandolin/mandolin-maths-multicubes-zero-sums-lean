import D5AtlasRawAxes
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
namespace D5AtlasRawFirstBoxes
noncomputable section
open Polynomial D5AtlasRawAxes
variable {K:Type*}[Field K]
def dp (u v:K):K[X]:=C u*Polynomial.X^2+C v
def bp (u v x y w l:K):K[X]:=C (u*(y+w))*Polynomial.X^2-C (u*(x-y)+v*(w-l))*Polynomial.X+C (v*(x+l))
def jp (u v x y w l:K):K[X]:=C (u*(x-y))*Polynomial.X+C (v*(w-l))
theorem D_nonzero (u v:K)(h:u≠0∨v≠0):dp u v≠0:=by
  intro E
  have h0:=congrArg (fun p:K[X]=>p.coeff 0) E
  have h2:=congrArg (fun p:K[X]=>p.coeff 2) E
  simp [dp,coeff_add,coeff_C_mul,coeff_X_pow] at h0 h2
  exact h.elim (fun H=>H h2) (fun H=>H h0)
theorem B_nonzero (u v x y w l:K)
    (h:u*(y+w)≠0∨u*(x-y)+v*(w-l)≠0∨v*(x+l)≠0):bp u v x y w l≠0:=by
  intro E
  have h0:=congrArg (fun p:K[X]=>p.coeff 0) E
  have h1:=congrArg (fun p:K[X]=>p.coeff 1) E
  have h2:=congrArg (fun p:K[X]=>p.coeff 2) E
  simp only [bp,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  have H2:u*(y+w)=0:=mul_eq_zero.mpr h2
  have H1:u*(x-y)+v*(w-l)=0:=by linear_combination -h1
  have H0:v*(x+l)=0:=mul_eq_zero.mpr h0
  exact h.elim (fun H=>H H2) (fun H=>H.elim (fun I=>I H1) (fun I=>I H0))

/-- If both actual second pair guards vanish identically, compare
    the exact coefficients on the single affine b=1 chart. -/
theorem guard_nonzero (u v x y w l:K)(h2:(2:K)≠0)
    (h:u*(x-y)≠0∨v*(w-l)≠0)
    (E1:(C (2*w-(x+y+w+l)))*dp u v=2*jp u v x y w l)
    (E2:(C (2*x-(x+y+w+l)))*dp u v=2*Polynomial.X*jp u v x y w l):False:=by
  have T:=congrArg (fun p:K[X]=>p.coeff 1) E1
  have E2':(C (2*x-(x+y+w+l)))*dp u v=C (2*(u*(x-y)))*Polynomial.X^2+C (2*(v*(w-l)))*Polynomial.X:=by
    rw [E2]
    simp only [jp,map_mul,map_ofNat]
    ring
  have I:=congrArg (fun p:K[X]=>p.coeff 1) E2'
  have Two:C (2:K)=(2:K[X]):=map_ofNat _ _
  rw [←Two] at T
  simp only [dp,jp,mul_add,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at T I
  norm_num at T I
  have hu:u*(x-y)=0:=mul_eq_zero.mpr (T.resolve_left h2)
  have hv:v*(w-l)=0:=mul_eq_zero.mpr (I.resolve_left h2)
  exact h.elim (fun H=>H hu) (fun H=>H hv)
#print axioms D_nonzero
#print axioms B_nonzero
#print axioms guard_nonzero
end
end D5AtlasRawFirstBoxes

