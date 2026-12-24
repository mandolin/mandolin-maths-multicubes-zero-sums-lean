import D6SourceMultiCommonPortMap
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap D6FormalActualPorts
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port I A
lemma crtSum_map (f:A→+*B)(d:I→A){m:Nat}(p:Fin m→PA):
 portMap f (crtSum d p)=crtSum (f∘d) (portMap f∘p):=by
 unfold crtSum
 exact foldFn_map f d p
lemma qOut_map (f:A→+*B){m:Nat}(q:Fin m→A)(i:Fin m):
 f (qOut q i)=qOut (f∘q) i:=by simp [qOut,map_prod,Function.comp_apply]
lemma crtTotalQ_map (f:A→+*B){m:Nat}(q:Fin m→A):
 f (crtTotalQ q)=crtTotalQ (f∘q):=by simp [crtTotalQ,map_prod,Function.comp_apply]
lemma crtQij_map (f:A→+*B){m:Nat}(q:Fin m→A)(i j:Fin m):
 f (crtQij q i j)=crtQij (f∘q) i j:=by simp [crtQij,map_prod,Function.comp_apply]
lemma crtG0_map (f:A→+*B)(raw:Fin 11→A):
 portMap f∘(crtG0 raw:Fin 12→PA)=crtG0 (f∘raw):=by
 funext k
 by_cases hk:k.val<11 <;> simp [crtG0,Function.comp_apply,const_map,hk]
theorem sourceCommonG_map (f:A→+*B)(d:I→A){m:Nat}(q:Fin m→A)(h:Fin m→PA)(c:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA):
 portMap f∘sourceCommonG d q h c g0 tail=sourceCommonG (f∘d) (f∘q) (portMap f∘h) (fun i=>portMap f∘c i) (portMap f∘g0) (portMap f∘tail):=by
 funext k
 simp only [Function.comp_apply,sourceCommonG]
 split
 · simp only [add_map,mul_map,const_map,crtTotalQ_map,crtSum_map,qOut_map,Function.comp_apply]
   congr 2
   congr 1
   funext i
   simp only [Function.comp_apply,mul_map,const_map,qOut_map]
 · rfl
#print axioms sourceCommonG_map
end AtlasD6SourceMultiCRT
