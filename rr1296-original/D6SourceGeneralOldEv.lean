import D6SourceGeneralOldLow
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualFixedBasis
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
theorem sourceNormGeneral_old_ev (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q eu ei:C0)(a:Fin 24→PA)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei)):
 let V:=D6FormalActualPorts.value φ d
 let U:=V (toPort u)
 let I0:=V (toPort i)
 let Q:=V (toPort q)
 let v:=V∘a
 sourceEvalPoly φ d (fun p=>p.ev U I0 Q) (sourceNormGeneral r T d u i q eu ei a)=
 normP (generalAB r) (fixedStart U I0 (generalBasis r T) v):=by
 dsimp only
 rw [sourceNormGeneral_actual_ev φ d hd r T u i q eu ei a hu hi]
 obtain ⟨h0,h1,h2⟩:=generalPack_old r T (D6FormalActualPorts.value φ d∘a) (fun p=>p.ev (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q))) _ _ (generalInitialPair_ev r T _ _ _ _)
 rw [h0,h1,h2]
 unfold normP GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP
 simp only [map_ofNat] <;> ring
lemma sourceHGeneral_old_ev (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(x:Tag)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei)):
 let V:=D6FormalActualPorts.value φ d
 let U:=V (toPort u)
 let I0:=V (toPort i)
 let Q:=V (toPort q)
 sourceEvalPoly φ d (fun p=>p.ev U I0 Q) (sourceHGeneral d u i q eu ei (tagExp x))=prodH x U I0:=by
 dsimp only
 rw [sourceHGeneral_actual_ev φ d hd u i q eu ei _ hu hi,scaledH_tag]
#print axioms sourceNormGeneral_old_ev
#print axioms sourceHGeneral_old_ev
end AtlasD6SourceCell
