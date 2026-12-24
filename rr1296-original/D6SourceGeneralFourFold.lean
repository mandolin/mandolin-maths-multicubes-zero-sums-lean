import D6SourceGeneralFibreStep
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral GammaActualActiveFloor D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts AtlasD6PortMap AtlasD6StageMap
variable {A B K:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def physicalFoldGeneral (d raw:Fin 364→A){h m la lb lc:Nat}(st:Stage A h 28 m)(a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)
 (f0 f1:RawFibre A 2)(f2 f3:RawFibre A 5):=
 physicalFibreGeneral d raw 3 (physicalFibreGeneral d raw 2 (physicalFibreGeneral d raw 1 (physicalFibreGeneral d raw 0 st a b c f0) a b c f1) a b c f2) a b c f3
theorem physicalFoldGeneral_map (f:A→+*B)(d raw:Fin 364→A){h m la lb lc:Nat}(st:Stage A h 28 m)(a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)
 (f0 f1:RawFibre A 2)(f2 f3:RawFibre A 5):
 stageMap f (physicalFoldGeneral d raw st a b c f0 f1 f2 f3)=physicalFoldGeneral (f∘d) (f∘raw) (stageMap f st) (portMap f∘a) (portMap f∘b) (portMap f∘c) (rawFibreMap f f0) (rawFibreMap f f1) (rawFibreMap f f2) (rawFibreMap f f3):=by
 unfold physicalFoldGeneral
 rw [physicalFibreGeneral_map,physicalFibreGeneral_map,physicalFibreGeneral_map,physicalFibreGeneral_map]
theorem physicalFoldGeneral_residual (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(N:K[X]){h m la lb lc:Nat}(st:Stage A h 28 m)(a:Fin la→PT)(b:Fin lb→PT)(c:Fin lc→PT)
 (f0 f1:RawFibre A 2)(f2 f3:RawFibre A 5)
 (hr:residual φ d q N st)
 (h0:legalStep φ d q N st (materializeGeneral d raw 0 a b c st.H f0))
 (h1:let s:=physicalFibreGeneral d raw 0 st a b c f0;legalStep φ d q N s (materializeGeneral d raw 1 a b c s.H f1))
 (h2:let s:=physicalFibreGeneral d raw 1 (physicalFibreGeneral d raw 0 st a b c f0) a b c f1;legalStep φ d q N s (materializeGeneral d raw 2 a b c s.H f2))
 (h3:let s:=physicalFibreGeneral d raw 2 (physicalFibreGeneral d raw 1 (physicalFibreGeneral d raw 0 st a b c f0) a b c f1) a b c f2;legalStep φ d q N s (materializeGeneral d raw 3 a b c s.H f3)):
 residual φ d q N (physicalFoldGeneral d raw st a b c f0 f1 f2 f3):=by
 exact useFibre_preserves φ d hd q N _ _ (useFibre_preserves φ d hd q N _ _ (useFibre_preserves φ d hd q N _ _ (useFibre_preserves φ d hd q N st _ hr h0) h1) h2) h3
#print axioms physicalFoldGeneral_map
#print axioms physicalFoldGeneral_residual
end AtlasD6SourceCell
