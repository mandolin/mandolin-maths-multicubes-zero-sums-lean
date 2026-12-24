import D6CleanLateEMap
namespace AtlasD6StageMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6G4Map AtlasD6LateYMap AtlasD6ErrorTapeMap AtlasD6LateEMap AtlasD6LiftMap AtlasD6KxMap AtlasD6ActualStarterHN AtlasD6ActualStartupLift D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1PhysicalOrchestration D6Tag1FixedDV D6Tag1ActualUpperPorts D6ActualMovingTwo
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
def stageMap (f:A→+*B){h l m:Nat}(s:Stage A h l m):Stage B h l m:=⟨portMap f∘s.H,portMap f∘s.G,portMap f∘s.err⟩
def fibreMap (f:A→+*B){n:Nat}(x:Fibre A n):Fibre B n:=⟨portMap f∘x.D,portMap f∘x.target,portMap f∘x.inv,portMap f x.e⟩
def rawFibreMap (f:A→+*B){n:Nat}(x:RawFibre A n):RawFibre B n:=⟨portMap f∘x.D,portMap f∘x.u,portMap f∘x.z,portMap f∘x.v⟩
lemma pad_map (f:A→+*B){n:Nat}(a:Fin n→PA):portMap f∘padded (List.ofFn a)=padded (List.ofFn (portMap f∘a)):=by
 funext j;rw [Function.comp_apply,padded_map,List.map_ofFn]
lemma removeE_map (f:A→+*B)(d:Fin 364→A)(D:Nat→PA){n l m:Nat}(G:Fin l→PA)(err:Fin m→PA)(t iv:Fin n→PA)(e:PA):
 portMap f∘removeE d D G err t iv e=removeE (f∘d) (portMap f∘D) (portMap f∘G) (portMap f∘err) (portMap f∘t) (portMap f∘iv) (portMap f e):=by
 simp only [removeE,remFn_map,addT_map,mt_map,negT_map,sc_map]
lemma stageStep_map (f:A→+*B)(d:Fin 364→A){n h l m:Nat}(s:Stage A h l m)(D:Fin (n+1)→PA)(t iv:Fin n→PA)(e:PA):
 stageMap f (stageStep d s D t iv e)=stageStep (f∘d) (stageMap f s) (portMap f∘D) (portMap f∘t) (portMap f∘iv) (portMap f e):=by
 unfold stageStep stageMap
 simp only [removeH,removeErr,mt_map,quotFn_map,pad_map,removeE_map,addT_map]
lemma onAdj_map (f:A→+*B)(d:Fin 364→A){l m n:Nat}(x:Fin l→PA)(y:Fin m→PA)(t:Fin n→PA):
 portMap f∘onAdj d x y t=onAdj (f∘d) (portMap f∘x) (portMap f∘y) (portMap f∘t):=by
 simp only [onAdj,addT_map,mt_map,negT_map]
lemma onErr_map (f:A→+*B)(d:Fin 364→A){n:Nat}(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA)(z:Fin n→PA):
 portMap f∘onErr d a b c z=onErr (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘z):=by
 simp only [onErr,addT_map,mt_map,negT_map,cubeT_map,pole_map,sc_map,const_map,map_ofNat]
lemma onFibre_map (f:A→+*B)(d:Fin 364→A){n:Nat}(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA)(u z v:Fin n→PA)(D:Fin (n+1)→PA):
 portMap f∘onFiberTape d a b c u z v D=onFiberTape (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘u) (portMap f∘z) (portMap f∘v) (portMap f∘D):=by
 simp only [onFiberTape,remFn_map,pad_map,addT_map,mt_map,negT_map,onAdj_map,onErr_map]
lemma supportInv_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n l:Nat}(D:Fin (n+2)→PA)(H:Fin l→PA):
 portMap f∘supportInv d raw j D H=supportInv (f∘d) (f∘raw) j (portMap f∘D) (portMap f∘H):=by
 funext k;change portMap f (supportInv d raw j D H k)=_
 unfold supportInv actualSupportInv
 rw [mul_map,inv1,supportAdj_map,support_map,List.map_ofFn,pad_map]
 rfl
lemma supportE_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n l:Nat}(D:Fin (n+2)→PA)(H:Fin l→PA):
 portMap f (supportE d raw j D H)=supportE (f∘d) (f∘raw) j (portMap f∘D) (portMap f∘H):=by
 unfold supportE actualSupportInv
 rw [inv2,support_map,List.map_ofFn,pad_map];rfl
lemma materialize_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n l:Nat}(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA)(H:Fin l→PA)(x:RawFibre A n):
 fibreMap f (materializeFibre d raw j a b c H x)=materializeFibre (f∘d) (f∘raw) j (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (rawFibreMap f x):=by
 unfold materializeFibre rawFibreMap fibreMap
 simp only [onFibre_map,supportInv_map,supportE_map]
theorem physicalFibreStep_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n h l m:Nat}(s:Stage A h l m)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA)(x:RawFibre A n):
 stageMap f (physicalFibreStep d raw j s a b c x)=physicalFibreStep (f∘d) (f∘raw) j (stageMap f s) (portMap f∘a) (portMap f∘b) (portMap f∘c) (rawFibreMap f x):=by
 unfold physicalFibreStep useFibre
 rw [stageStep_map,←show (fibreMap f (materializeFibre d raw j a b c s.H x)).D=portMap f∘(materializeFibre d raw j a b c s.H x).D from rfl]
 rw [←show (fibreMap f (materializeFibre d raw j a b c s.H x)).target=portMap f∘(materializeFibre d raw j a b c s.H x).target from rfl]
 rw [←show (fibreMap f (materializeFibre d raw j a b c s.H x)).inv=portMap f∘(materializeFibre d raw j a b c s.H x).inv from rfl]
 rw [←show (fibreMap f (materializeFibre d raw j a b c s.H x)).e=portMap f (materializeFibre d raw j a b c s.H x).e from rfl]
 rw [materialize_map];rfl
#print axioms physicalFibreStep_map
end AtlasD6StageMap