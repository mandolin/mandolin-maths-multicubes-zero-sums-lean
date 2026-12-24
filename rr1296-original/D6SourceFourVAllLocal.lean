import D6SourceFourVLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6SupportLocality D6FormalActualPorts D6Tag1ActualProjective D6Tag1ActualUpperPorts D6PhysicalMovingInputs D6ActualMovingRest D6ActualMovingTwo D6PhysicalActualELiteral D6LiteralTapes D6Tag1PhysicalOrchestration D6ActualVmat D6ActualProjectedTagOne
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma lowConstant3_local {S:Fin 364→Prop}{v:(Fin 364→A)→PT}(hv:Local S v)(k:Fin 3):Local S (fun d=>lowConstant3 (v d) k):=by
 fin_cases k <;> first | exact hv | exact const_local S 0
lemma lowConstant6_local {S:Fin 364→Prop}{v:(Fin 364→A)→PT}(hv:Local S v)(k:Fin 6):Local S (fun d=>lowConstant6 (v d) k):=by
 fin_cases k <;> first | exact hv | exact const_local S 0
lemma v1_local {S:Fin 364→Prop}{b t E:(Fin 364→A)→PT}(q:A)(hb:Local S b)(ht:Local S t)(he:Local S E):Local S (fun d=>v1 d q (b d) (t d) (E d)):=by
 exact mul_local (const_local S (-8192)) (add_local (mul_local ht (add_local (const_local S 2) (mul_local (const_local S q) ht))) (mul_local (mul_local hb hb) he))
lemma vTape_local {S:Fin 364→Prop}{b t E:(Fin 364→A)→PT}(q:A)(hb:Local S b)(ht:Local S t)(he:Local S E)(i:Fin 7):Local S (fun d=>vTape d q (b d) (t d) (E d) i):=by
 have hp:Local S (fun (_:Fin 364→A)=>poleP i):=tapeP_local S i
 have hf:Local S (fun (_:Fin 364→A)=>D6ActualMovingTwo.poleF i):=by fin_cases i <;> exact const_local S _
 exact add_local (mul_local hp (pErr_local (const_local S 1) ht (const_local S q))) (neg_local (mul_local hf (mul_local (pow_local hb 3) he)))
lemma v3_local {S:Fin 364→Prop}{b t E f a h:(Fin 364→A)→PT}(q:A)(hb:Local S b)(ht:Local S t)(he:Local S E)(hf:Local S f)(ha:Local S a)(hh:Local S h):Local S (fun d=>v3 d q (b d) (t d) (E d) (f d) (a d) (h d)):=by
 have h0:=add_local (add_local (const_local S 2) (mul_local (const_local S q) ht)) (neg_local (mul_local (const_local S 4) hb))
 have h1:=add_local (mul_local ht h0) (mul_local (mul_local he hb) hb)
 exact mul_local (mul_local (const_local S (-32768)) hb) (add_local (pErr_local (const_local S 1) hh (const_local S q)) (mul_local (mul_local (mul_local h1 hf) hf) (pow_local ha 3)))
theorem fourV_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)
 (hX:∀j,DenSupport Early (P.x j))(hY:∀j,DenSupport Early (P.y j))(hZ:∀j,DenSupport Early (P.z j))(hE:∀j,DenSupport Early (P.E j))(j:Fin 4)(k:Fin (width j)):
 Local Early (fun d=>fourStageV d raw q P j k):=by
 let p:=fun j d=>projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)
 have he (j:Fin 4):Local Early (fun d=>(p j d).2.2):=projectiveE_local raw q j _ _ _ _ (hX j) (hY j) (hZ j) (hE j)
 have hx (j:Fin 4):Local Early (fun d=>(p j d).1):=projectX_local raw q j _ _ (hX j) (hZ j)
 have hy (j:Fin 4):Local Early (fun d=>(p j d).2.1):=projectY_local raw q j _ _ (hY j) (hZ j)
 fin_cases j
 · exact lowConstant3_local (mul_local (const_local Early 8192) (he 0)) k
 · have ht:=inverse_local 167 (by change 167<207;decide:Early 167) (raw 167) (raw 168) _ (hy 1)
   exact lowConstant3_local (v1_local q ht.1 ht.2 (he 1)) k
 · have ht:=inverse_local 169 (by change 169<207;decide:Early 169) (raw 169) (raw 170) _ (hx 2)
   have hD:∀i,Local Early (fun d=>padded (List.ofFn (dt2 ((p 2 d).2.1))) i):=padded_local _ (dt2_local _ (hy 2))
   exact initial_local 6 _ _ hD (vTape_local q ht.1 ht.2 (he 2)) k
 · have ht:=inverse_local 171 (by change 171<207;decide:Early 171) (raw 171) (raw 172) _ (add_local (hy 3) (const_local Early 2))
   have hf:=add_local (const_local Early 1) (neg_local (mul_local (const_local Early 4) ht.1))
   have hh:=inverse_local 173 (by change 173<207;decide:Early 173) (raw 173) (raw 174) _ hf
   exact lowConstant6_local (v3_local q ht.1 ht.2 (he 3) hf hh.1 hh.2) k
#print axioms fourV_local
end AtlasD6SourceCell