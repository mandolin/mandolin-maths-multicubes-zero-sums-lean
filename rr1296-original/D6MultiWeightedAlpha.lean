import D6MultiUpper
set_option linter.all false
namespace AtlasD6MultiUpper
open Matrix Polynomial AdjoinRoot D6FormalActualPorts GammaUpperProductionCore
open AtlasD6WeightedUpper AtlasD6WeightedUpperMap AtlasD6PortMap AtlasD6PortOpsMap
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (Fin 364) A
def repeatSlots {T:Type*}{m:Nat}(M:Fin m→T)(wt:Fin m→Nat):List T:=
 (List.ofFn fun i:Fin m=>List.replicate (wt i) (M i)).flatten
lemma repeatSlots_map {T U:Type*}{m:Nat}(f:T→U)(M:Fin m→T)(wt:Fin m→Nat):
 (repeatSlots M wt).map f=repeatSlots (f∘M) wt:=by
 simp [repeatSlots,List.map_flatten,List.map_ofFn,List.map_replicate,Function.comp_def]
lemma repeatSlots_prod {T:Type*}[CommMonoid T]{m:Nat}(M:Fin m→T)(wt:Fin m→Nat):
 (repeatSlots M wt).prod=∏ i,M i^wt i:=by
 simp [repeatSlots,List.prod_flatten,List.map_ofFn,List.prod_replicate,List.prod_ofFn]
theorem physical_ordered_weighted_alpha (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (f:K[X])(hf:f.Monic){m:Nat}(α:Fin m→AdjoinRoot f)
 (M:Fin m→Matrix (Fin f.natDegree) (Fin f.natDegree) PA)(wt:Fin m→Nat)
 (hm:∀i,(M i).map (value φ d)=alphaMatrix f hf (α i)):
 (orderedPortProduct d (repeatSlots M wt)).map (value φ d)=alphaMatrix f hf (∏i,α i^wt i):=by
 rw [←repeatSlots_prod α wt]
 apply orderedPortProduct_alpha φ d hd f hf
 rw [repeatSlots_map,repeatSlots_map]
 congr 1
 funext j
 exact hm j
#print axioms physical_ordered_weighted_alpha
end AtlasD6MultiUpper