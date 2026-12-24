import D6SourceMultiCommonPortMap
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port I A
lemma genericMulTape_map (f:A→+*B)(d:I→A){n m:Nat}(a:Fin n→PA)(b:Fin m→PA)(k:Nat):
 portMap f (mulTape d a b k)=mulTape (f∘d) (portMap f∘a) (portMap f∘b) k:=by
 unfold mulTape terms
 rw [fold_map,const_map,map_zero]
 congr 1
 simp [List.map_flatten,List.map_ofFn,Function.comp_def,apply_ite,mul_map,const_map]
lemma crtMul_map (f:A→+*B)(d:I→A){n m:Nat}(a:Fin n→PA)(b:Fin m→PA):
 portMap f∘crtMul d a b=crtMul (f∘d) (portMap f∘a) (portMap f∘b):=by
 funext k;exact genericMulTape_map f d a b k.val
lemma crtAdd_map (f:A→+*B)(d:I→A){n m:Nat}(a:Fin n→PA)(b:Fin m→PA):
 portMap f∘crtAdd d a b=crtAdd (f∘d) (portMap f∘a) (portMap f∘b):=by
 funext k
 simp [Function.comp_apply,crtAdd,add_map,crtPad_map]
lemma crtScale_map (f:A→+*B){n:Nat}(v:PA)(a:Fin n→PA):
 portMap f∘crtScale v a=crtScale (portMap f v) (portMap f∘a):=by
 funext k;simp [Function.comp_apply,crtScale,mul_map]
#print axioms crtMul_map
#print axioms crtAdd_map
#print axioms crtScale_map
end AtlasD6SourceMultiCRT
