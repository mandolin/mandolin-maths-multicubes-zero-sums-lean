import RR1296D4B2PivotAuditQuadratic
import Mathlib.Tactic.Ring
namespace RR1296D4B2PivotAuditNormFactors
open RR1296D4B2PivotAuditQuadratic
abbrev RF:=Fin 6→F
abbrev V3:=Fin 3→F
def srcBar (a:RF):RF:=![
 a 0^2-a 3^2-2*(a 1*a 2-a 4*a 5),
 2*(a 2^2-a 5^2)-(a 0*a 1-a 3*a 4),
 a 1^2-a 4^2-(a 0*a 2-a 3*a 5),
 2*a 0*a 3-2*(a 1*a 5+a 4*a 2),
 4*a 2*a 5-(a 0*a 4+a 3*a 1),
 2*a 1*a 4-(a 0*a 5+a 3*a 2)]
def lo (a:RF):V3:=![a 0,a 1,a 2]
def hi (a:RF):V3:=![a 3,a 4,a 5]
def m3 (a b:V3):V3:=![a 0*b 0+2*(a 1*b 2+a 2*b 1),a 0*b 1+a 1*b 0+2*a 2*b 2,a 0*b 2+a 1*b 1+a 2*b 0]
def m6 (a b:RF):RF:=
 let r:=m3 (lo a) (lo b)-m3 (hi a) (hi b)
 let s:=m3 (lo a) (hi b)+m3 (hi a) (lo b)
 ![r 0,r 1,r 2,s 0,s 1,s 2]
def srcT (a:RF):RF:=m6 a (srcBar a)
def srcN (a:RF):F:=(srcT a 0)^2+(srcT a 3)^2
def U:F:=42704
def I:F:=17682
def scaled (a:RF)(i:F):V3:=![a 0+i*a 3,U*(a 1+i*a 4),U^2*(a 2+i*a 5)]
def lin (v:V3):F:=v 0+v 1+v 2
def qx (v:V3):F:=v 0-v 2
def qy (v:V3):F:=v 1-v 2
def qn (v:V3):F:=qx v^2-qx v*qy v+qy v^2
set_option maxHeartbeats 3000000
lemma triple_norm_form (a:RF)(i:F)(hi2:i^2= -1):
 srcT a 0+i*srcT a 3=(a 0+i*a 3)^3+2*(a 1+i*a 4)^3+4*(a 2+i*a 5)^3-
 6*(a 0+i*a 3)*(a 1+i*a 4)*(a 2+i*a 5):=by
 simp [srcT,srcBar,m6,m3,lo,hi]
 linear_combination hi2*(-(3*a 0*a 3^2+i*a 3^3)-2*(3*a 1*a 4^2+i*a 4^3)-4*(3*a 2*a 5^2+i*a 5^3)+6*(a 0*a 4*a 5+a 3*a 1*a 5+a 3*a 4*a 2+i*a 3*a 4*a 5))
lemma cubic_product_identity (v:V3):lin v*qn v=v 0^3+v 1^3+v 2^3-3*v 0*v 1*v 2:=by
 simp [lin,qn,qx,qy];ring
lemma scaled_norm_form (a:RF)(i:F):
 lin (scaled a i)*qn (scaled a i)=
 (a 0+i*a 3)^3+2*(a 1+i*a 4)^3+4*(a 2+i*a 5)^3-
 6*(a 0+i*a 3)*(a 1+i*a 4)*(a 2+i*a 5):=by
 rw [cubic_product_identity]
 have hu:U^3=2:=by decide
 have h6:U^6=4:=by calc
  U^6=(U^3)^2:=by rw [←pow_mul]
  _=4:=by rw [hu];ring
 change (a 0+i*a 3)^3+(U*(a 1+i*a 4))^3+(U^2*(a 2+i*a 5))^3-
   3*(a 0+i*a 3)*(U*(a 1+i*a 4))*(U^2*(a 2+i*a 5))=_
 rw [mul_pow,mul_pow,←pow_mul,hu,h6]
 linear_combination -3*(a 0+i*a 3)*(a 1+i*a 4)*(a 2+i*a 5)*hu
lemma cubic_norm_plus (a:RF):
 srcT a 0+I*srcT a 3=lin (scaled a I)*qn (scaled a I):=by
 rw [triple_norm_form a I (by decide),scaled_norm_form]
lemma cubic_norm_minus (a:RF):
 srcT a 0-I*srcT a 3=lin (scaled a (-I))*qn (scaled a (-I)):=by
 rw [scaled_norm_form,←triple_norm_form a (-I) (by decide)]
 ring
lemma srcNorm_factors (a:RF):
 srcN a=(lin (scaled a I)*qn (scaled a I))*(lin (scaled a (-I))*qn (scaled a (-I))):=by
 rw [←cubic_norm_plus,←cubic_norm_minus]
 unfold srcN
 have HI:I^2= -1:=by decide
 linear_combination HI*(srcT a 3)^2
lemma four_factors_norm_nonzero (a:RF)
 (h1:lin (scaled a I)≠0)(h2:qx (scaled a I)≠0∨qy (scaled a I)≠0)
 (h3:lin (scaled a (-I))≠0)(h4:qx (scaled a (-I))≠0∨qy (scaled a (-I))≠0):
 srcN a≠0:=by
 rw [srcNorm_factors]
 exact mul_ne_zero (mul_ne_zero h1 (quadratic_norm_nonzero _ _ h2)) (mul_ne_zero h3 (quadratic_norm_nonzero _ _ h4))
#print axioms cubic_norm_plus
#print axioms cubic_norm_minus
#print axioms four_factors_norm_nonzero
end RR1296D4B2PivotAuditNormFactors



