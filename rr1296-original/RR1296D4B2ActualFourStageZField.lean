import RR1296D4B2ActualProjectedFieldFull
namespace RR1296D4B2ActualFourStageZField
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6Tag1ActualProjective D6ActualMovingRest D6ActualMovingTwo D6Tag1ActualCRT D6ActualVmat
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
abbrev PT:=Port (Fin 364) ℤ
lemma lowPad6_poly_field {K:Type*}[Field K](φ:ℤ→+*K)(d:Fin 364→ℤ)(v:Fin 5→PT):
 pol φ d (lowPad6 v)=pol φ d v:=by
 ext k
 unfold pol
 rw [polyOf_coeff,polyOf_coeff]
 by_cases hk:k<6
 · rw [dif_pos hk]
   unfold lowPad6 bankTape
   by_cases h:k<5 <;> simp [h,value_const]
 · have h:¬k<5:=by omega
   rw [dif_neg hk,dif_neg h]
lemma actual_fourStageZ_field {K:Type*}[Field K](φ:ℤ→+*K)(d raw:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)(q:ℤ)(P:FourLowerPorts ℤ):
 let U:=fun j=>projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)
 let a:=fun j=>value φ d (U j).1
 let b:=fun j=>value φ d (U j).2.1
 let b2:=value φ d (x2Inv d raw q (U 2).1).1
 let b3:=value φ d (y3Inv d raw q (U 3).2.1).1
 let a3:=value φ d (f3Inv d raw q (U 3).2.1).1
 pol φ d (fourStageZ d raw q P 0)=C (32*a 0) ∧
 pol φ d (fourStageZ d raw q P 1)=C (-8*a 1)*X^2 ∧
 pol φ d (fourStageZ d raw q P 2)=C b2*X*(C (8*b 2)+X^3) ∧
 pol φ d (fourStageZ d raw q P 3)=C (-2*a 3*b3*a3)*X^4:=by
 dsimp only
 let U:=fun j=>projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)
 let t:=x2Inv d raw q (U 2).1
 let b:=y3Inv d raw q (U 3).2.1
 let a:=f3Inv d raw q (U 3).2.1
 refine ⟨?_,?_,?_,?_⟩
 · change pol φ d (lowConstant3 (z0 (U 0).1))=_
   rw [lowConstant3_poly]
   simp [z0,value_mul,value_const,U]
 · change polyOf (value φ d ∘ z1 (U 1).1)=_
   exact (actual_low_tapes φ d hd q (U 1).1 (U 1).1 (U 1).1 (U 1).1 (U 1).1 (U 1).1 (U 1).1).2.2.1
 · change pol φ d (lowPad6 (zTape t.1 (U 2).2.1))=_
   rw [lowPad6_poly_field]
   exact (actual_two_tapes φ d hd q t.1 t.2 (U 2).2.1 (U 2).2.2).1
 · change pol φ d (lowPad6 (z3 (U 3).1 b.1 a.1))=_
   rw [lowPad6_poly_field]
   exact (actual_low_tapes φ d hd q (U 3).1 b.1 b.2 (U 3).2.2 (f3Value d raw q (U 3).2.1) a.1 a.2).2.2.2.2.1
#print axioms actual_fourStageZ_field
end RR1296D4B2ActualFourStageZField

