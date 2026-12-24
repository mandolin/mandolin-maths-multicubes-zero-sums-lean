import D6SourceGeneralOnFiber
import D6CleanStageMap
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6LiteralAdjMV GammaActualActiveFloor D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts AtlasD6PortMap AtlasD6PortOpsMap AtlasD6StageMap AtlasD6LateEMap AtlasD6SupportBankMap AtlasD6ErrorTapeMap AtlasD6LateYMap
variable {A B K:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def materializeGeneral (d raw : Fin 364→A) (j : Fin 4) {n l la lb lc:Nat}
    (a : Fin la→PT) (b : Fin lb→PT) (c : Fin lc→PT) (H : Fin l→PT)
    (f : RawFibre A n) : Fibre A (n+1) :=
  ⟨f.D,onFiberGeneral d a b c f.u f.z f.v f.D,supportInv d raw j f.D H,supportE d raw j f.D H⟩
theorem materializeGeneral_legal [CharZero K] (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (j : Fin 4) {n h l m la lb lc:Nat} (st : Stage A h l m)
    (a : Fin la→PT) (b : Fin lb→PT) (c : Fin lc→PT) (f : RawFibre A n)
    (hm : (pol φ d f.D).Monic) (hn : (pol φ d f.D).natDegree=n+1)
    (hz : ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v)
    (hu : (pol φ d a+pol φ d b*pol φ d f.z+pol φ d c*(pol φ d f.z)^2)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.u)
    (hr : d (supportRead j)=raw (supportRead j)*
      (actualSupportD d n (padded (List.ofFn f.D)) (List.ofFn st.H)).1.num+raw (supportReadNext j)*q) :
    legalStep φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c))
      st (materializeGeneral d raw j a b c st.H f) :=
  ⟨hm,hn,onFiberGeneral_residual φ d hd q a b c f.u f.z f.v f.D hm hn hz hu,
    supportInv_rem φ d raw hd q j f.D st.H hm hn hr⟩
noncomputable def physicalFibreGeneral (d raw : Fin 364→A) (j : Fin 4)
    {n h l m la lb lc:Nat} (st : Stage A h l m)
    (a : Fin la→PT) (b : Fin lb→PT) (c : Fin lc→PT) (f : RawFibre A n) :=
  useFibre d st (materializeGeneral d raw j a b c st.H f)
lemma onErrGeneral_map (f:A→+*B)(d:Fin 364→A){n la lb lc:Nat}(a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)(z:Fin n→PT):
 portMap f∘onErrGeneral d a b c z=onErrGeneral (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘z):=by
 simp only [onErrGeneral,addT_map,mt_map,negT_map,cubeT_map,pole_map,sc_map,const_map,map_ofNat]
lemma onFiberGeneral_map (f:A→+*B)(d:Fin 364→A){n la lb lc:Nat}(a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)(u z v:Fin n→PT)(D:Fin (n+1)→PT):
 portMap f∘onFiberGeneral d a b c u z v D=onFiberGeneral (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘u) (portMap f∘z) (portMap f∘v) (portMap f∘D):=by
 simp only [onFiberGeneral,remFn_map,pad_map,addT_map,mt_map,negT_map,onAdj_map,onErrGeneral_map]
lemma materializeGeneral_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n l la lb lc:Nat}(a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)(H:Fin l→PT)(x:RawFibre A n):
 fibreMap f (materializeGeneral d raw j a b c H x)=materializeGeneral (f∘d) (f∘raw) j (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (rawFibreMap f x):=by
 unfold materializeGeneral rawFibreMap fibreMap
 simp only [onFiberGeneral_map,supportInv_map,supportE_map]
theorem physicalFibreGeneral_map (f:A→+*B)(d raw:Fin 364→A)(j:Fin 4){n h l m la lb lc:Nat}(s:Stage A h l m)(a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)(x:RawFibre A n):
 stageMap f (physicalFibreGeneral d raw j s a b c x)=physicalFibreGeneral (f∘d) (f∘raw) j (stageMap f s) (portMap f∘a) (portMap f∘b) (portMap f∘c) (rawFibreMap f x):=by
 unfold physicalFibreGeneral useFibre
 rw [stageStep_map,←show (fibreMap f (materializeGeneral d raw j a b c s.H x)).D=portMap f∘(materializeGeneral d raw j a b c s.H x).D from rfl]
 rw [←show (fibreMap f (materializeGeneral d raw j a b c s.H x)).target=portMap f∘(materializeGeneral d raw j a b c s.H x).target from rfl]
 rw [←show (fibreMap f (materializeGeneral d raw j a b c s.H x)).inv=portMap f∘(materializeGeneral d raw j a b c s.H x).inv from rfl]
 rw [←show (fibreMap f (materializeGeneral d raw j a b c s.H x)).e=portMap f (materializeGeneral d raw j a b c s.H x).e from rfl]
 rw [materializeGeneral_map];rfl
#print axioms materializeGeneral_legal
#print axioms physicalFibreGeneral_map
end AtlasD6SourceCell
