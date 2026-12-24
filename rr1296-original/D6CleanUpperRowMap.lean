import D6CleanUpperBankMap
namespace AtlasD6UpperRowMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6UpperBankMap AtlasD6LiftErrorMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma shift_map (f:A→+*B){n:Nat}(p:Fin n→PA)(k:Nat):
 portMap f (shiftTape p k)=shiftTape (portMap f∘p) k:=by
 cases k
 · simp [shiftTape,const_map]
 · exact bank_map f p _
lemma vStep_map (f:A→+*B)(d:Fin 364→A)(F:Fin 34→PA)(v:Fin 33→PA):
 portMap f∘vStepTag1 d F v=vStepTag1 (f∘d) (portMap f∘F) (portMap f∘v):=by
 funext k;change portMap f (vStepTag1 d F v k)=_
 unfold vStepTag1
 rw [pSub_map,shift_map,mul_map]
 rfl
lemma beforeE_map (f:A→+*B)(d:Fin 364→A)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 portMap f∘beforeEStep d Ef v e=beforeEStep (f∘d) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 funext k
 unfold beforeEStep
 simp only [Function.comp_apply]
 split <;> simp [pSub_map,shift_map,mul_map]
lemma eStep_map (f:A→+*B)(d:Fin 364→A)(D:Fin 10→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 portMap f∘eStepTag1 d D Ef v e=eStepTag1 (f∘d) (portMap f∘D) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 funext k;change portMap f (eStepTag1 d D Ef v e k)=_
 unfold eStepTag1
 rw [pRem_map,bankTape_fn,beforeE_map]
theorem rows_map (f:A→+*B)(d:Fin 364→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA)(n:Nat):
 (portMap f∘(tag1Rows d D F Ef v e n).1,portMap f∘(tag1Rows d D F Ef v e n).2)=tag1Rows (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   simp only [tag1Rows,vStep_map,eStep_map]
   have hv:portMap f∘(tag1Rows d D F Ef v e n).1=(tag1Rows (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n).1:=congrArg Prod.fst ih
   have he:portMap f∘(tag1Rows d D F Ef v e n).2=(tag1Rows (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e) n).2:=congrArg Prod.snd ih
   rw [hv,he]
lemma tag1M_map (f:A→+*B)(d:Fin 364→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 (tag1M d D F Ef v e).map (portMap f)=tag1M (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 ext i j
 exact congrFun (congrArg Prod.fst (rows_map f d D F Ef v e j.val)) i
lemma tag1N_map (f:A→+*B)(d:Fin 364→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 (tag1N d D F Ef v e).map (portMap f)=tag1N (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 ext i j
 change portMap f (tag1N d D F Ef v e i j)=_
 unfold tag1N
 split
 · exact congrFun (congrArg Prod.snd (rows_map f d D F Ef v e j.val)) _
 · exact congrFun (congrArg Prod.fst (rows_map f d D F Ef v e j.val)) _
lemma slotN_map (f:A→+*B)(d:Fin 364→A)(D:Fin 10→PA)(F:Fin 34→PA)(Ef:Fin 9→PA)(v:Fin 33→PA)(e:Fin 9→PA):
 portMap f (physicalSlotN d D F Ef v e)=physicalSlotN (f∘d) (portMap f∘D) (portMap f∘F) (portMap f∘Ef) (portMap f∘v) (portMap f∘e):=by
 unfold physicalSlotN
 rw [detport_map,tag1N_map]
 have h:portMap f∘(fun _:Fin 33=>pConst (I:=Fin 364) (0:A))=(fun _:Fin 33=>pConst (0:B)):=by funext j;simp [Function.comp_apply,const_map]
 rw [h]
#print axioms tag1M_map
#print axioms slotN_map
end AtlasD6UpperRowMap
