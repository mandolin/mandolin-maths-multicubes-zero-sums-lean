import RR1296D3KummerSampleDCast2
import RR1296D3KummerSampleQCast2
import RR1296D3KummerScaleSmall2
namespace RR1296D3KummerBezout
open Polynomial
theorem actual_fixedY_literal_guards [Fact (Nat.Prime 100049)]
 {R K:Type*}[CommRing R][Field K]
 (f:R→+*K)(g:R→+*F)(hf:Function.Injective f)
 (u:R)(hu:g u=42704)(h2:(2:K)≠0)
 (i:Nat)(hi:i<8) :
 let c:=entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 (dLiteral (R:=K) c.fibre).resultant (quarticLiteral (f u) c.fixed) (dd i) 4≠0 := by
 dsimp only
 let c:=entries[i]?.getD ⟨0,0,[],[],[],[]⟩
 change (dLiteral (R:=K) c.fibre).resultant (quarticLiteral (f u) c.fixed) (dd i) 4≠0
 have hD : (dLiteral (R:=R) c.fibre).map g = listPoly c.d := by
   rw [dLiteral_map]; exact sample_d_literal i hi
 have hQ : (q2Literal u c.fixed).map g = listPoly c.q := by
   rw [q2Literal_map,hu]; exact sample_q2_literal i hi
 have hQf : (q2Literal u c.fixed).map f=C (2:K)*quarticLiteral (f u) c.fixed := by
   rw [q2Literal_map,q2Literal_scale _ _ h2]
 have H := actual_same_model_guard f g hf (dLiteral (R:=R) c.fibre)
    (q2Literal u c.fixed) (quarticLiteral (f u) c.fixed) i hi hD hQ hQf
 rw [dLiteral_map] at H
 exact H

#print axioms actual_fixedY_literal_guards
end RR1296D3KummerBezout

