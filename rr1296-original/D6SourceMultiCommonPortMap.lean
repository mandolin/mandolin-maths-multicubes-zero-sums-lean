import D6SourceMultiCRTJoined
import D6CleanPortOpsMap
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SourceExactAudit D6FormalActualPorts D6Tag1ActualUpperPorts
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port I A
theorem sourceWindowStep_map (f:A→+*B)(d:I→A)(D p:Nat→PA)(b n i:Nat):
 portMap f (sourceWindowStep d D p b n i)=sourceWindowStep (f∘d) (portMap f∘D) (portMap f∘p) b n i:=by
 unfold sourceWindowStep pSub
 split <;> simp only [Function.comp_apply,add_map,neg_map,mul_map]
theorem sourceWindowRem_map (f:A→+*B)(d:I→A)(D p:Nat→PA)(b n i:Nat):
 portMap f (sourceWindowRem d D b p n i)=sourceWindowRem (f∘d) (portMap f∘D) b (portMap f∘p) n i:=by
 induction n generalizing p with
 | zero=>rfl
 | succ n ih=>
   rw [sourceWindowRem,sourceWindowRem,ih]
   congr 1
   funext k
   exact sourceWindowStep_map f d D p b n k
lemma crtPad_map (f:A→+*B){n:Nat}(a:Fin n→PA)(k:Nat):
 portMap f (padded (List.ofFn a) k)=padded (List.ofFn (portMap f∘a)) k:=by
 rw [padded_map,List.map_ofFn]
lemma sharedInv_map (f:A→+*B)(d:I→A){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(i:Fin m):
 (portMap f (sharedInv d q j η ξ i).1,portMap f (sharedInv d q j η ξ i).2)
 =sharedInv (f∘d) (f∘q) j (f∘η) (f∘ξ) i:=by
 unfold sharedInv
 rw [inv_map,const_map]
 simp [qOut,map_prod,Function.comp_apply]
theorem sourceCommonC_map (f:A→+*B)(d:I→A)(D:Fin 10→PA)(Y:Fin 9→PA)(g0:Fin 12→PA):
 portMap f∘sourceCommonC d D Y g0=sourceCommonC (f∘d) (portMap f∘D) (portMap f∘Y) (portMap f∘g0):=by
 funext k
 simp only [Function.comp_apply,sourceCommonC]
 rw [sourceWindowRem_map]
 congr 1
 · funext k;exact crtPad_map f D k
 · funext k
   simp only [Function.comp_apply,pSub,add_map,neg_map,crtPad_map]
#print axioms sourceCommonC_map
#print axioms sharedInv_map
end AtlasD6SourceMultiCRT
