import D6SourceStartupMap
import D6SourceResidual
import D6CleanStageMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6StageMap D6FormalActualPorts D6Tag1FixedDV D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
local notation "PA" => Port (Fin 364) A
attribute [local irreducible] sourceHcoeff sourceNcoeff
theorem sourceDV_grounded (S:Subring A)(d:Fin 364→A)(u i q eu ei:C0)(D t:Nat→KP)(hD:∀k,GroundedKx S (D k))(ht:∀k,GroundedKx S (t k))(m n k:Nat):
 GroundedKx S (sourceKxDV d u i q eu ei D t m n k):=by
 unfold sourceKxDV
 induction n generalizing t with
 | zero=>exact ht k
 | succ j ih=>
   rw [dv]
   exact ih _ (fun l=>sourceRow_grounded S d u i q eu ei D t hD ht m j l)
theorem sourceStartupDV_grounded (S:Subring A)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA)(k:Nat):
 GroundedKx S (sourceStartupDV d u i q eu ei a k):=by
 unfold sourceStartupDV
 exact sourceDV_grounded S d u i q eu ei _ _ (sourceHcoeff_grounded S d u i q eu ei) (sourceNcoeff_grounded S d u i q eu ei a) 6 28 k
theorem readKxPort_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:Fin 364→A)(u i q:C0)(x:KP)(hx:GroundedKx S x):
 portMap f (readKxPort d u i q x)=readKxPort (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (kxMap f x):=by
 unfold readKxPort
 rw [←cellMap_port,cellMap_val f S hS d u i q x.c x.e hx]
 rfl
theorem sourceStartupStage_map (f:A→+*B)(S:Subring A)(hS:∀a∈S,f a=0→a=0)(d:Fin 364→A)(u i q eu ei:C0)
 (hu:Grounded S u)(hi:Grounded S i)(heu:Grounded S eu)(hei:Grounded S ei)(a:Fin 24→PA):
 stageMap f (sourceStartupStage d u i q eu ei a)=sourceStartupStage (f∘d) (cellMap f u) (cellMap f i) (cellMap f q) (cellMap f eu) (cellMap f ei) (portMap f∘a):=by
 unfold stageMap sourceStartupStage
 congr 1
 · funext k
   change portMap f (sourceStartupH d u i q eu ei k)=_
   unfold sourceStartupH
   rw [readKxPort_map f S hS _ _ _ _ _ (sourceHcoeff_grounded S d u i q eu ei k.val),sourceHcoeff_map f S hS d u i q eu ei hu hi heu hei]
 · funext k
   change portMap f (sourceStartupG d u i q eu ei a k)=_
   unfold sourceStartupG
   rw [readKxPort_map f S hS _ _ _ _ _ (sourceStartupDV_grounded S d u i q eu ei a (6+k.val)),sourceStartupDV_map f S hS d u i q eu ei hu hi heu hei]
 · funext k
   change portMap f (sourceStartupE d u i q eu ei a k)=_
   unfold sourceStartupE literalStartupErr34
   unfold bankTape
   split_ifs
   · rw [←cellMap_port]
     have h:=congrArg SourceKx.e (sourceStartupDV_map f S hS d u i q eu ei hu hi heu hei a k.val)
     exact congrArg toPort h
   · simpa only [map_zero] using AtlasD6PortMap.const_map (I:=Fin 364) f 0
#print axioms sourceStartupStage_map
end AtlasD6SourceCell
