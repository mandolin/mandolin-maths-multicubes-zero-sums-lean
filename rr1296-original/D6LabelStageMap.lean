import D6LabelRootLocal
import D6CleanStageMap
set_option linter.all false
namespace AtlasD6LabelStageMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6G4Map AtlasD6LateYMap AtlasD6ErrorTapeMap AtlasD6LateEMap AtlasD6StageMap AtlasD6GenericLabelFibre AtlasD6GenericLabelFold
open D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1PhysicalOrchestration
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma label_onErr_map (f:A→+*B)(d:Fin 364→A){n na nb nc:Nat}(a:Fin na→PA)(b:Fin nb→PA)(c:Fin nc→PA)(z:Fin n→PA):
 portMap f∘label_onErr d a b c z=label_onErr (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘z):=by
 simp only [label_onErr,addT_map,mt_map,negT_map,cubeT_map,pole_map,sc_map,const_map,map_ofNat]
lemma label_onFibre_map (f:A→+*B)(d:Fin 364→A){n na nb nc:Nat}(a:Fin na→PA)(b:Fin nb→PA)(c:Fin nc→PA)(u z v:Fin n→PA)(D:Fin (n+1)→PA):
 portMap f∘label_onFiberTape d a b c u z v D=label_onFiberTape (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘u) (portMap f∘z) (portMap f∘v) (portMap f∘D):=by
 simp only [label_onFiberTape,remFn_map,pad_map,addT_map,mt_map,negT_map,onAdj_map,label_onErr_map]

lemma label_materialize_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n l na nb nc:Nat}(a:Fin na→PA)(b:Fin nb→PA)(c:Fin nc→PA)(H:Fin l→PA)(x:RawFibre A n):
 fibreMap f (label_materializeFibre d raw j a b c H x)=label_materializeFibre (f∘d) (f∘raw) j (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (rawFibreMap f x):=by
 unfold label_materializeFibre rawFibreMap fibreMap
 simp only [label_onFibre_map,supportInv_map,supportE_map]
theorem labelStep_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n h l m na nb nc:Nat}(s:Stage A h l m)(a:Fin na→PA)(b:Fin nb→PA)(c:Fin nc→PA)(x:RawFibre A n):
 stageMap f (labelStep d raw j s a b c x)=labelStep (f∘d) (f∘raw) j (stageMap f s) (portMap f∘a) (portMap f∘b) (portMap f∘c) (rawFibreMap f x):=by
 unfold labelStep useFibre
 rw [stageStep_map,←show (fibreMap f (label_materializeFibre d raw j a b c s.H x)).D=portMap f∘(label_materializeFibre d raw j a b c s.H x).D from rfl]
 rw [←show (fibreMap f (label_materializeFibre d raw j a b c s.H x)).target=portMap f∘(label_materializeFibre d raw j a b c s.H x).target from rfl]
 rw [←show (fibreMap f (label_materializeFibre d raw j a b c s.H x)).inv=portMap f∘(label_materializeFibre d raw j a b c s.H x).inv from rfl]
 rw [←show (fibreMap f (label_materializeFibre d raw j a b c s.H x)).e=portMap f (label_materializeFibre d raw j a b c s.H x).e from rfl]
 rw [label_materialize_map];rfl

#print axioms labelStep_map
end AtlasD6LabelStageMap