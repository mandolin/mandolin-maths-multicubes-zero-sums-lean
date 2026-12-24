import D6SourceGeneralStage
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6StageMap D6FormalActualPorts
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
local notation "PA" => Port (Fin 364) A
attribute [local irreducible] sourceHGeneral sourceNormGeneral sourceGeneralHcoeff sourceGeneralNcoeff
lemma sourceGeneralHcoeff_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(exp:Fin 9→Nat)(d:Fin 364→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(j:Nat):
 kxMap f (sourceGeneralHcoeff exp d u i q eu ei j)=sourceGeneralHcoeff exp (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) j:=by
 rw [sourceGeneralHcoeff,asKx_map,atomMap_atOrZero,sourceHGeneral_map f S hS d u i q eu ei hu hi heu hei exp,sourceGeneralHcoeff]
lemma sourceGeneralNcoeff_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→PA)(j:Nat):
 kxMap f (sourceGeneralNcoeff r T d u i q eu ei a j)=sourceGeneralNcoeff r T (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a) j:=by
 rw [sourceGeneralNcoeff,asKx_map,atomMap_atOrZero,sourceNormGeneral_map f S hS r T d u i q eu ei hu hi heu hei,sourceGeneralNcoeff]
theorem sourceGeneralDV_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→PA)(j:Nat):
 kxMap f (sourceGeneralDV m r exp T d u i q eu ei a j)=sourceGeneralDV m r exp T (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a) j:=by
 unfold sourceGeneralDV
 rw [sourceDV_map f S hS d u i q eu ei hu hi heu hei _ _ (sourceGeneralHcoeff_grounded S exp d u i q eu ei) (sourceGeneralNcoeff_grounded S r T d u i q eu ei a)]
 congr 1
 · exact funext (sourceGeneralHcoeff_map f S hS exp d u i q eu ei hu hi heu hei)
 · exact funext (sourceGeneralNcoeff_map f S hS r T d u i q eu ei hu hi heu hei a)
theorem sourceGeneralStage_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→PA):
 stageMap f (sourceGeneralStage m r exp T d u i q eu ei a)=sourceGeneralStage m r exp T (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a):=by
 unfold stageMap sourceGeneralStage
 congr 1
 · funext j
   change portMap f (sourceGeneralStartupH m exp d u i q eu ei j)=_
   unfold sourceGeneralStartupH
   rw [readKxPort_map f S hS _ _ _ _ _ (sourceGeneralHcoeff_grounded S exp d u i q eu ei j.val),sourceGeneralHcoeff_map f S hS exp d u i q eu ei hu hi heu hei]
 · funext j
   change portMap f (sourceGeneralStartupG m r exp T d u i q eu ei a j)=_
   unfold sourceGeneralStartupG
   rw [readKxPort_map f S hS _ _ _ _ _ (sourceGeneralDV_grounded S m r exp T d u i q eu ei a (m+j.val)),sourceGeneralDV_map f S hS m r exp T d u i q eu ei hu hi heu hei]
 · funext j
   change portMap f (sourceGeneralStartupE m r exp T d u i q eu ei a j)=_
   unfold sourceGeneralStartupE
   split_ifs
   · rw [←cellMap_port]
     exact congrArg toPort (congrArg SourceKx.e (sourceGeneralDV_map f S hS m r exp T d u i q eu ei hu hi heu hei a j.val))
   · simpa only [map_zero] using const_map (I:=Fin 364) f 0
   · rw [←cellMap_port]
     exact congrArg toPort (congrArg SourceKx.e (sourceGeneralNcoeff_map f S hS r T d u i q eu ei hu hi heu hei a j.val))
#print axioms sourceGeneralStage_map
end AtlasD6SourceCell
