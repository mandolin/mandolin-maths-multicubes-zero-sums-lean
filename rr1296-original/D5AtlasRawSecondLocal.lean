import D5AtlasRawAxes
import Mathlib.Algebra.Polynomial.Roots
namespace D5AtlasRawSecondLocal
open Polynomial D5AtlasRawAxes D5RayMove
noncomputable section
variable {K:Type*}[Field K]
def dP (B v:K):K[X]:=Polynomial.X^2+C (v*B)
def vP (B v A D E:K):K[X]:=C A*Polynomial.X^2-C (B*D)*Polynomial.X+C (v*E*B)
/-- The actual W5 polynomial on k=1. -/
def zRawP (Q:Fin 5→K):K[X]:=C (Q 4)*Polynomial.X^2+C ((Q 0+Q 2)*(Q 0-Q 2))*Polynomial.X+
  C ((Q 1+Q 4)*(Q 0+Q 2)*Q 1)
def yRawP (Q:Fin 5→K):K[X]:=C (Q 1-Q 3)*Polynomial.X^2-C ((Q 0+Q 2)*(Q 0-Q 2))*Polynomial.X+
  C ((Q 1+Q 4)*(Q 0+Q 2)*(Q 4-Q 3))
/-- Actual raw second box has a genuinely nonzero Y or Z guard,
    unless cubic and B nonzero fail. This avoids imposing
    three independent nonzero guards. -/
theorem Y_or_Z_nonzero (Q:Fin 5→K)(hB:Q 0+Q 2≠0)(h2:(2:K)≠0)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0):
    yRawP Q≠0∨zRawP Q≠0:=by
  by_contra! E
  have Z2:=congrArg (fun f:K[X]=>f.coeff 2) E.2
  have Z1:=congrArg (fun f:K[X]=>f.coeff 1) E.2
  have Z0:=congrArg (fun f:K[X]=>f.coeff 0) E.2
  have Y2:=congrArg (fun f:K[X]=>f.coeff 2) E.1
  simp only [zRawP,yRawP,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_zero] at Z2 Z1 Z0 Y2
  norm_num at Z2 Z1 Z0 Y2
  have q4:Q 4=0:=Z2
  have q02:Q 0=Q 2:=sub_eq_zero.mp (Z1.resolve_left hB)
  have q13:Q 1=Q 3:=sub_eq_zero.mp Y2
  have Z0':(Q 1+Q 4)*(Q 0+Q 2)*Q 1=0:=by
    exact mul_eq_zero.mpr (Z0.imp mul_eq_zero.mpr id)
  rw [q4,add_zero] at Z0'
  have q1:Q 1=0:=by
    by_contra H
    exact mul_ne_zero (mul_ne_zero H hB) H Z0'
  have q3:Q 3=0:=q13 ▸ q1
  simp only [q1,q3,q4,←q02,zero_pow (by decide:3≠0),add_zero] at hC
  have hh:(2:K)*Q 0^3=0:=by linear_combination hC
  have q0:Q 0=0:=by
    by_contra H
    exact pow_ne_zero 3 H ((mul_eq_zero.mp hh).resolve_left h2)
  apply hB
  rw [←q02,q0,zero_add]

theorem second_V_nonzero (Q:Fin 5→K)(hB:Q 0+Q 2≠0)
    (hA:Q 1+Q 3≠0∨Q 0-Q 2≠0):
    vP (Q 0+Q 2) (Q 1+Q 4) (Q 1+Q 3) (Q 0-Q 2) (Q 4+Q 3)≠0:=by
  intro E
  have H2:=congrArg (fun f:K[X]=>f.coeff 2) E
  have H1:=congrArg (fun f:K[X]=>f.coeff 1) E
  simp only [vP,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,coeff_zero] at H2 H1
  norm_num at H2 H1
  exact hA.elim (fun H=>H H2) (fun H=>H (H1.resolve_left hB))

theorem actual_second_eval (Q:Fin 5→K)(a:K):
    let W:=secondW Q a 1
    U W=(Q 0+Q 2)*(dP (Q 0+Q 2) (Q 1+Q 4)).eval a ∧
    V W=(vP (Q 0+Q 2) (Q 1+Q 4) (Q 1+Q 3) (Q 0-Q 2) (Q 4+Q 3)).eval a ∧
    Y W=(yRawP Q).eval a ∧ Z W=(zRawP Q).eval a:=by
  simp [U,V,Y,Z,secondW,dP,vP,yRawP,zRawP]
  exact ⟨by ring,by ring,by ring,by ring⟩
#print axioms Y_or_Z_nonzero
#print axioms second_V_nonzero
#print axioms actual_second_eval
end
end D5AtlasRawSecondLocal

