import D6SourceMultiActualUpperTape
import D6CleanPortOpsMap
import D6CleanUpperBankMap
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6LiftErrorMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT Matrix
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (I) A
lemma genericPSub_map (f:A→+*B)(d:I→A)(x y:PA):
 portMap f (pSub d x y)=pSub (f∘d) (portMap f x) (portMap f y):=by simp [pSub,add_map,neg_map]
lemma genericBankTape_map (f:A→+*B){n:Nat}(a:Fin n→PA)(k:Nat):
 portMap f (generalBankTape a k)=generalBankTape (portMap f∘a) k:=by
 by_cases hk:k<n <;> simp [generalBankTape,hk,Function.comp_apply,const_map]
lemma genericBankTape_fn (f:A→+*B){n:Nat}(a:Fin n→PA):
 portMap f∘generalBankTape a=generalBankTape (portMap f∘a):=funext (genericBankTape_map f a)
lemma genericPRem_map (f:A→+*B)(d:I→A)(D p:Nat→PA)(b n k:Nat):
 portMap f (pMonicRem d D b p n k)=pMonicRem (f∘d) (portMap f∘D) b (portMap f∘p) n k:=by
 induction n generalizing p with
 | zero=>rfl
 | succ n ih=>
   rw [pMonicRem,pMonicRem,ih]
   congr 1
   funext j
   by_cases hj:n≤j <;> simp [pMonicStep,hj,Function.comp_apply,genericPSub_map,mul_map]
lemma genericShift_map (f:A→+*B){n:Nat}(p:Fin n→PA)(k:Nat):
 portMap f (generalShiftTape p k)=generalShiftTape (portMap f∘p) k:=by
 cases k
 · simp [generalShiftTape,const_map]
 · exact genericBankTape_map f p _
lemma genericVStep_map (f:A→+*B)(d:I→A)(F:Fin 34→PA)(v:Fin 33→PA):
 portMap f∘generalVStep d F v=generalVStep (f∘d) (portMap f∘F) (portMap f∘v):=by
 funext k;change portMap f (generalVStep d F v k)=_
 unfold generalVStep
 rw [genericPSub_map,genericShift_map,mul_map]
 rfl
lemma genericBeforeE_map (f:A→+*B)(d:I→A)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 portMap f∘generalBeforeEStep d Ef v e=generalBeforeEStep (f∘d) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 funext k
 unfold generalBeforeEStep
 simp only [Function.comp_apply]
 split <;> simp [genericPSub_map,genericShift_map,mul_map]
lemma genericEStep_map (f:A→+*B)(d:I→A)(D:Fin 10→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 portMap f∘generalEStep d D Ef v e=generalEStep (f∘d) (portMap f∘D) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 funext k;change portMap f (generalEStep d D Ef v e k)=_
 unfold generalEStep
 rw [genericPRem_map,genericBankTape_fn,genericBeforeE_map]
theorem genericRows_map (f:A→+*B)(d:I→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA)(n:Nat):
 (portMap f∘(genericRows d D F Ef v e n).1,portMap f∘(genericRows d D F Ef v e n).2)=genericRows (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   simp only [genericRows,genericVStep_map,genericEStep_map]
   have hv:portMap f∘(genericRows d D F Ef v e n).1=(genericRows (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n).1:=congrArg Prod.fst ih
   have he:portMap f∘(genericRows d D F Ef v e n).2=(genericRows (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n).2:=congrArg Prod.snd ih
   rw [hv,he]
lemma genericM_map (f:A→+*B)(d:I→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 (genericM d D F Ef v e).map (portMap f)=genericM (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 ext i j
 exact congrFun (congrArg Prod.fst (genericRows_map f d D F Ef v e j.val)) i
lemma genericN_map (f:A→+*B)(d:I→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 (genericN d D F Ef v e).map (portMap f)=genericN (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 ext i j
 change portMap f (genericN d D F Ef v e i j)=_
 unfold genericN
 split
 · exact congrFun (congrArg Prod.snd (genericRows_map f d D F Ef v e j.val)) _
 · exact congrFun (congrArg Prod.fst (genericRows_map f d D F Ef v e j.val)) _
lemma genericSlotN_map (f:A→+*B)(d:I→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 portMap f (genericPhysicalSlotN d D F Ef v e)=genericPhysicalSlotN (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 unfold genericPhysicalSlotN
 rw [detport_map,genericN_map]
 have h:portMap f∘(fun _:Fin 33=>pConst (I:=I) (0:A))=(fun _:Fin 33=>pConst (0:B)):=by funext j;simp [Function.comp_apply,const_map]
 rw [h]
#print axioms genericM_map
#print axioms genericSlotN_map
end AtlasD6SourceMultiCRT

