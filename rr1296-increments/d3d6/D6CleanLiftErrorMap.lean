import D6CleanLiftMap
namespace AtlasD6LiftErrorMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6KxMap AtlasD6LiftMap AtlasD6ActualStarterHN AtlasD6ActualStartupLift D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts D6Tag1ActualCRT
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma bank_map (f:A→+*B){n:Nat}(a:Fin n→PA)(k:Nat):
 portMap f (bankTape a k)=bankTape (portMap f∘a) k:=by
 unfold bankTape
 split <;> simp [Function.comp_apply,const_map]
theorem lift_Emap (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(a:Fin 24→PA):
 portMap f∘(lift d u i q eu ei a).2=(lift (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (portMap f∘a)).2 := by
 funext j
 unfold lift fixedStartupLift literalStartupErr34
 rw [Function.comp_apply,bank_map]
 have hv:=dv_map' f d u i q eu ei (H d u i q eu ei) (N d u i q eu ei a) 6 28
 rw [Hmap,Nmap] at hv
 have he:(portMap f∘(fun k:Fin 6=>(sourceDV (kxSub d) (kxMul d u i q eu ei) (H d u i q eu ei) 6 (N d u i q eu ei a) 28 k.val).e))=(fun k:Fin 6=>(sourceDV (kxSub (f∘d)) (kxMul (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei)) (H (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei)) 6 (N (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (portMap f∘a)) 28 k.val).e):=by
   funext k; exact congrArg PhysicalKx.e (congrFun hv k.val)
 rw [he]
#print axioms lift_Emap
end AtlasD6LiftErrorMap