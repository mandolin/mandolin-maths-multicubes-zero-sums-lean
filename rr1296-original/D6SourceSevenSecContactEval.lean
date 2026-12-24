import D6SourceSevenSecContact
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
theorem sec_contact_from_eval (A W:Fin 5→R[X])(c:R)
 (hc:c≠0)(hA:cube A=0)(hW:cube W=0)(h0:∀j,(W j).eval 0=c*(A j).eval 0)(j:Fin 5):
 X^3∣sec A W j:=by
 let Y:=fun j=>(W j-C c*A j).divX
 have hv:∀j,(W j-C c*A j).coeff 0=0:=by
   intro j
   rw [Polynomial.coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,h0,sub_self]
 have he:W=(fun j=>C c*A j+X*Y j):=by
   funext j
   have h:=X_mul_divX_add (W j-C c*A j)
   rw [hv j,map_zero,add_zero] at h
   change X*Y j=W j-C c*A j at h
   rw [h]
   ring
 rw [he]
 apply sec_contact_X3 A Y (C c) hA ?_ ?_ j
 · rw [←he];exact hW
 · simpa using hc
#print axioms sec_contact_from_eval
end AtlasD6SevenActual
