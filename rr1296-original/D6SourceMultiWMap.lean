import D6SourceMultiGMap
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap D6FormalActualPorts
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port I A
lemma wFold_map (f:A→+*B)(d:I→A){m:Nat}(i:Fin m)(a:Fin m→PA)(l:List (Fin m))(p:PA):
 portMap f (l.foldl (fun w j=>if j=i then w else pAdd d w (a j)) p)=
 l.foldl (fun w j=>if j=i then w else pAdd (f∘d) w (portMap f (a j))) (portMap f p):=by
 induction l generalizing p with
 | nil=>rfl
 | cons j l ih=>by_cases hj:j=i <;> simp [List.foldl_cons,hj,ih,add_map]
theorem sourceCommonW_map (f:A→+*B)(d:I→A){m:Nat}(q:Fin m→A)(h t:Fin m→PA)(c:Fin m→Fin 9→PA)(tail:Fin 9→PA)(i:Fin m):
 portMap f∘sourceCommonW d q h t c tail i=sourceCommonW (f∘d) (f∘q) (portMap f∘h) (portMap f∘t) (fun i=>portMap f∘c i) (portMap f∘tail) i:=by
 funext k
 simp only [Function.comp_apply,sourceCommonW,wFold_map,add_map,mul_map,const_map,qOut_map]
 congr 1
 funext w j
 by_cases hj:j=i <;> simp [hj,mul_map,const_map,crtQij_map]
theorem actualCommonG_map (f:A→+*B)(d:I→A){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA):
 portMap f∘actualCommonG d q j η ξ D Y g0 tail=
 actualCommonG (f∘d) (f∘q) j (f∘η) (f∘ξ) (fun i=>portMap f∘D i) (fun i=>portMap f∘Y i) (portMap f∘g0) (portMap f∘tail):=by
 unfold actualCommonG
 rw [sourceCommonG_map]
 congr 1
 · funext i
   exact congrArg Prod.fst (sharedInv_map f d q j η ξ i)
 · funext i
   exact sourceCommonC_map f d (D i) (Y i) g0
theorem actualCommonW_map (f:A→+*B)(d:I→A){m:Nat}(q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA)(i:Fin m):
 portMap f∘actualCommonW d q j η ξ D Y g0 tail i=
 actualCommonW (f∘d) (f∘q) j (f∘η) (f∘ξ) (fun i=>portMap f∘D i) (fun i=>portMap f∘Y i) (portMap f∘g0) (portMap f∘tail) i:=by
 unfold actualCommonW
 rw [sourceCommonW_map]
 congr 1
 · funext i
   exact congrArg Prod.fst (sharedInv_map f d q j η ξ i)
 · funext i
   exact congrArg Prod.snd (sharedInv_map f d q j η ξ i)
 · funext i
   exact sourceCommonC_map f d (D i) (Y i) g0
#print axioms actualCommonG_map
#print axioms actualCommonW_map
end AtlasD6SourceMultiCRT
