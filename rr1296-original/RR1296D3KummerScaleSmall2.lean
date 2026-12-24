import RR1296D3KummerLiteralMaps2
namespace RR1296D3KummerBezout
open Polynomial

/-- Literal source quartic, copied exactly rather than depending on the old unavailable D3 closure. -/
noncomputable def quarticLiteral {K:Type*}[Field K](u:K)(q:Nat):K[X] :=
 let m:K:=if q=6 then 1 else -1
 X^4+C (m^3*(u+u^2))*X^3+
 C (m^2*(2+u+u^2/2))*X^2+C (m*(1+u+u^2/2))*X+C (u^2/2)

theorem q2Literal_scale {K:Type*}[Field K](u:K)(q:Nat)(h2:(2:K)≠0):
 q2Literal u q=C (2:K)*quarticLiteral u q := by
 unfold q2Literal quarticLiteral
 set m : K := if q=6 then 1 else -1
 have h0 : (2:K)*(u^2/2)=u^2 := by rw [mul_comm,div_mul_cancel₀ _ h2]
 have h1 : (2:K)*(m*(1+u+u^2/2))=m*(2+2*u+u^2) := by
   rw [mul_left_comm (2:K) m]
   apply congrArg (fun t:K => m*t)
   rw [mul_add,mul_add,mul_one,h0]
 have h2' : (2:K)*(m^2*(2+u+u^2/2))=m^2*(4+2*u+u^2) := by
   rw [mul_left_comm (2:K) (m^2)]
   apply congrArg (fun t:K => m^2*t)
   rw [mul_add,mul_add,h0]
   have h4 : (2:K)*2=4 := by norm_num
   rw [h4]
 have h3 : (2:K)*(m^3*(u+u^2))=2*m^3*(u+u^2) := (mul_assoc _ _ _).symm
 have H0 : (C (2:K):K[X])*C (u^2/2)=C (u^2) := by rw [←map_mul,h0]
 have H1 : (C (2:K):K[X])*(C (m*(1+u+u^2/2))*X)=C (m*(2+2*u+u^2))*X := by
   rw [←mul_assoc,←map_mul,h1]
 have H2 : (C (2:K):K[X])*(C (m^2*(2+u+u^2/2))*X^2)=C (m^2*(4+2*u+u^2))*X^2 := by
   rw [←mul_assoc,←map_mul,h2']
 have H3 : (C (2:K):K[X])*(C (m^3*(u+u^2))*X^3)=C (2*m^3*(u+u^2))*X^3 := by
   rw [←mul_assoc,←map_mul,h3]
 conv_rhs => rw [mul_add,mul_add,mul_add,mul_add]
 rw [H0,H1,H2,H3]
#print axioms q2Literal_scale
end RR1296D3KummerBezout

