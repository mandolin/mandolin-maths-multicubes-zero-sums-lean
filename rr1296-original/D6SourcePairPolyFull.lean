import D6SourcePairPolyEval
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial GammaActualKxLane D6LiteralTapes D6FormalActualPorts
variable {K:Type*}[Field K][CharZero K]
theorem pairEvalPoly_mul (u i q eu ei:K)(f:Pair K→K)(hz:f (scalarPair 0)=0)
 (hadd:∀x y,f (plus x y)=f x+f y)(hmul:∀x y,f (times u i q eu ei x y)=f x*f y)
 (a b:List (Pair K)):
 pairEvalPoly f (pairPolyMul u i q eu ei a b)=pairEvalPoly f a*pairEvalPoly f b:=by
 ext k
 rw [←pairAt_coeff f hz,pairPolyMul_evalCoeff u i q eu ei f hz hadd hmul]
 let A:Fin a.length→Port (Fin 1) K:=fun j=>pConst (f (pairAt a j.val))
 let B:Fin b.length→Port (Fin 1) K:=fun j=>pConst (f (pairAt b j.val))
 let d:Fin 1→K:=fun _=>1
 have hd:∀j,(RingHom.id K) (d j)≠0:=by simp [d]
 have h:=mulTape_coeff (RingHom.id K) d hd A B k
 rw [mulTape_value (RingHom.id K) d hd] at h
 simpa [A,B,pairEvalPoly,Function.comp_def,value_const] using h
theorem pairEvalPoly_add (f:Pair K→K)(hz:f (scalarPair 0)=0)
 (hadd:∀x y,f (plus x y)=f x+f y)(a b:List (Pair K)):
 pairEvalPoly f (pairPolyAdd a b)=pairEvalPoly f a+pairEvalPoly f b:=by
 ext k
 rw [←pairAt_coeff f hz,coeff_add,←pairAt_coeff f hz,←pairAt_coeff f hz]
 by_cases hk:k<max a.length b.length
 · unfold pairAt pairPolyAdd
   simp only [List.getElem?_map,List.getElem?_range,hk,if_true,Option.map_some,Option.getD_some,hadd]
   rfl
 · have ha:¬k<a.length:=by omega
   have hb:¬k<b.length:=by omega
   unfold pairAt pairPolyAdd
   simp [List.getElem?_map,List.getElem?_range,hk,List.getElem?_eq_none (Nat.le_of_not_lt ha),List.getElem?_eq_none (Nat.le_of_not_lt hb),hz]
theorem pairEvalPoly_neg (f:Pair K→K)(hz:f (scalarPair 0)=0)
 (hneg:∀x,f (GammaActualKxLane.neg x)= -f x)(a:List (Pair K)):
 pairEvalPoly f (pairPolyNeg a)=-(pairEvalPoly f a):=by
 ext k
 rw [←pairAt_coeff f hz,coeff_neg,←pairAt_coeff f hz]
 unfold pairPolyNeg pairAt
 cases h:a[k]? <;> simp [List.getElem?_map,h,hz,hneg]
theorem pairEvalPoly_sub (f:Pair K→K)(hz:f (scalarPair 0)=0)
 (hadd:∀x y,f (plus x y)=f x+f y)(hneg:∀x,f (GammaActualKxLane.neg x)= -f x)(a b:List (Pair K)):
 pairEvalPoly f (pairPolySub a b)=pairEvalPoly f a-pairEvalPoly f b:=by
 rw [pairPolySub,pairEvalPoly_add f hz hadd,pairEvalPoly_neg f hz hneg,sub_eq_add_neg]
theorem pairEvalPoly_scale (u i q eu ei:K)(f:Pair K→K)(hz:f (scalarPair 0)=0)
 (hmul:∀x y,f (times u i q eu ei x y)=f x*f y)(a:List (Pair K))(b:Pair K):
 pairEvalPoly f (pairPolyScale u i q eu ei a b)=pairEvalPoly f a*C (f b):=by
 ext k
 rw [←pairAt_coeff f hz,coeff_mul_C,←pairAt_coeff f hz]
 unfold pairPolyScale pairAt
 cases h:a[k]? <;> simp [List.getElem?_map,h,hz,hmul]
theorem pairEvalPoly_nor (u i q eu ei:K)(f:Pair K→K)(hz:f (scalarPair 0)=0)(h3:f (scalarPair 3)=3)
 (hadd:∀x y,f (plus x y)=f x+f y)(hneg:∀x,f (GammaActualKxLane.neg x)= -f x)
 (hmul:∀x y,f (times u i q eu ei x y)=f x*f y)(a b c P:List (Pair K)):
 let A:=pairEvalPoly f a
 let B:=pairEvalPoly f b
 let C0:=pairEvalPoly f c
 let p:=pairEvalPoly f P
 pairEvalPoly f (pairNor u i q eu ei a b c P)=A^3+p*(B^3+p*C0^3)-Polynomial.C 3*p*A*B*C0:=by
 simp only [pairNor,pairPolyCb,pairPolySq,pairEvalPoly_sub f hz hadd hneg,pairEvalPoly_add f hz hadd,pairEvalPoly_mul u i q eu ei f hz hadd hmul,pairEvalPoly_scale u i q eu ei f hz hmul,h3]
 ring
#print axioms pairEvalPoly_nor
end AtlasD6SourceCell