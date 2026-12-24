import D6SourceZeroEarlyDZLocal
import D6SourceFourVAllLocal
import D6SourceTapeLocal
set_option linter.all false
namespace AtlasD6ZeroEarly
open D6ActualVmat D6ActualProjectedTagOne AtlasD6SourceCell AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6SupportLocality D6FormalActualPorts D6Tag1ActualProjective D6Tag1ActualUpperPorts D6PhysicalMovingInputs D6ActualMovingRest D6ActualMovingTwo D6PhysicalActualELiteral D6LiteralTapes D6Tag1PhysicalOrchestration
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma projInv_both_local (raw:Fin 364→A)(j:Fin 4)(Z:PT)(hZ:DenSupport ZeroEarly Z):
 Local ZeroEarly (fun d=>(projInv d raw j Z).1) ∧ Local ZeroEarly (fun d=>(projInv d raw j Z).2):=by
 have h:ZeroEarly (iRead j):=by change 143≤143+6*j.val ∧ 143+6*j.val<207;have:=j.isLt;omega
 exact inverse_local _ h _ _ _ (mul_local (const_local ZeroEarly (band j:A)) (simple_local Z hZ))
lemma projectXY_both_local (raw:Fin 364→A)(q:A)(j:Fin 4)(Z T:PT)(hZ:DenSupport ZeroEarly Z)(hT:DenSupport ZeroEarly T)(isy:Bool):
 Local ZeroEarly (fun d=>(projectXY d raw q j Z T isy).1) ∧ Local ZeroEarly (fun d=>(projectXY d raw q j Z T isy).2):=by
 have h:ZeroEarly (cRead j):=by change 143≤145+6*j.val ∧ 145+6*j.val<207;have:=j.isLt;omega
 exact center_local _ h _ _ _ _ _ (mul_local (projInv_both_local raw j Z hZ).1 (simple_local T hT))
theorem projectiveE_local (raw:Fin 364→A)(q:A)(j:Fin 4)(X Y Z E:PT)(hx:DenSupport ZeroEarly X)(hy:DenSupport ZeroEarly Y)(hz:DenSupport ZeroEarly Z)(he:DenSupport ZeroEarly E):
 Local ZeroEarly (fun d=>(projective d raw q j X Y Z E).2.2):=by
 obtain ⟨ha,hb⟩:=projInv_both_local raw j Z hz
 have hZ:=mul_local (const_local ZeroEarly (band j:A)) (simple_local Z hz)
 obtain ⟨hX,hXe⟩:=projectXY_both_local raw q j Z X hz hx false
 obtain ⟨hY,hYe⟩:=projectXY_both_local raw q j Z Y hz hy true
 have hX0:=mul_local ha (simple_local X hx)
 have hY0:=mul_local ha (simple_local Y hy)
 have hq:=const_local ZeroEarly q
 have h0:=mul_local (mul_local (const_local ZeroEarly (band j:A)) (pow_local ha 3)) (simple_local E he)
 have h1:=mul_local (const_local ZeroEarly (band j:A)) (pErr_local hX0 hXe hq)
 have h2:=mul_local (const_local ZeroEarly (phase j:A)) (pErr_local (mul_local ha hZ) (neg_local hb) hq)
 have h3:=add_local (mul_local hYe (add_local hY0 hY)) (neg_local (mul_local hb (pow_local hY0 2)))
 exact add_local (add_local (add_local h0 h1) h2) (neg_local h3)
#print axioms projectiveE_local

theorem fourV_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)
 (hX:∀j,DenSupport ZeroEarly (P.x j))(hY:∀j,DenSupport ZeroEarly (P.y j))(hZ:∀j,DenSupport ZeroEarly (P.z j))(hE:∀j,DenSupport ZeroEarly (P.E j))(j:Fin 4)(k:Fin (width j)):
 Local ZeroEarly (fun d=>fourStageV d raw q P j k):=by
 let p:=fun j d=>projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)
 have he (j:Fin 4):Local ZeroEarly (fun d=>(p j d).2.2):=projectiveE_local raw q j _ _ _ _ (hX j) (hY j) (hZ j) (hE j)
 have hx (j:Fin 4):Local ZeroEarly (fun d=>(p j d).1):=projectX_local raw q j _ _ (hX j) (hZ j)
 have hy (j:Fin 4):Local ZeroEarly (fun d=>(p j d).2.1):=projectY_local raw q j _ _ (hY j) (hZ j)
 fin_cases j
 · exact lowConstant3_local (mul_local (const_local ZeroEarly 8192) (he 0)) k
 · have ht:=inverse_local 167 (by decide :ZeroEarly 167) (raw 167) (raw 168) _ (hy 1)
   exact lowConstant3_local (v1_local q ht.1 ht.2 (he 1)) k
 · have ht:=inverse_local 169 (by decide :ZeroEarly 169) (raw 169) (raw 170) _ (hx 2)
   have hD:∀i,Local ZeroEarly (fun d=>padded (List.ofFn (dt2 ((p 2 d).2.1))) i):=padded_local _ (dt2_local _ (hy 2))
   exact initial_local 6 _ _ hD (vTape_local q ht.1 ht.2 (he 2)) k
 · have ht:=inverse_local 171 (by decide :ZeroEarly 171) (raw 171) (raw 172) _ (add_local (hy 3) (const_local ZeroEarly 2))
   have hf:=add_local (const_local ZeroEarly 1) (neg_local (mul_local (const_local ZeroEarly 4) ht.1))
   have hh:=inverse_local 173 (by decide :ZeroEarly 173) (raw 173) (raw 174) _ hf
   exact lowConstant6_local (v3_local q ht.1 ht.2 (he 3) hf hh.1 hh.2) k
#print axioms fourV_local
end AtlasD6ZeroEarly
