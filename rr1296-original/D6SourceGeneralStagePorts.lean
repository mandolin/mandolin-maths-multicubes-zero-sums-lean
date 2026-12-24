import D6SourceGeneralPackPorts
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualAllFixedNat GammaActualFixedStartJoined GammaActualActiveFloor
variable {A K:Type*}[CommRing A][Nontrivial A][DecidableEq A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
def labelRank (x:Tag):Nat:=x.n-3
lemma labelRank_pos (x:Tag):0<labelRank x:=by
 unfold labelRank Tag.n
 omega
lemma tagBound (x:Tag):x.dH+28≤3*labelRank x+10:=by
 have H:=actual_label_cutoff_arithmetic (flag x.b0) (flag x.b1) (flag x.b2) (flag x.b3) x.b4 x.b5 x.b6 x.b7
 change x.n≥6 ∧ 0≤x.l ∧ x.l≤2 ∧ x.dH+27=3*x.n-3*flag x.b1 at H
 unfold labelRank
 omega
theorem generalStage_residual_ports (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i eu ei:C0)(q:A)(x:Tag)(T:LabelBasis (labelRank x))(a:Fin 24→PT)(s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+φ q*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+φ q*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:φ q≠0)
 (old:∀ S J:K,(S=s∨S=s*w∨S=s*w^2)→(J=t∨J= -t)→OldRows S J x (generalAB (labelRank x)) (fixedStart S J (generalBasis (labelRank x) T) (D6FormalActualPorts.value φ d∘a))):
 let r:=labelRank x
 let qC:=Cell.plain q
 let A0:=generalPortA r T d u i qC a
 let B0:=generalPortB r T d u i qC a
 let C0':=generalPortC r T d u i qC a
 D6Tag1PhysicalOrchestration.residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d A0) (pol φ d B0) (pol φ d C0')) (sourceGeneralStage x.dH r (tagExp x) T d u i qC eu ei a):=by
 dsimp only
 have hq' : D6FormalActualPorts.value φ d (toPort (Cell.plain (I:=Fin 364) q))=φ q:=by simp [toPort,value_const]
 have hu' : (D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort (Cell.plain (I:=Fin 364) q))*D6FormalActualPorts.value φ d (toPort eu):=by rw [hq'];exact hu
 have hi' : (D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort (Cell.plain (I:=Fin 364) q))*D6FormalActualPorts.value φ d (toPort ei):=by rw [hq'];exact hi
 obtain ⟨hA,hB,hC⟩:=generalPorts_pack φ d hd (labelRank x) T u i (Cell.plain q) a
 unfold D6Tag1PhysicalOrchestration.residual sourceGeneralStage
 rw [hA,hB,hC,←sourceNormGeneral_actual_ev φ d hd (labelRank x) T u i (Cell.plain q) eu ei a hu' hi',sourceNormGeneral_old_ev φ d hd (labelRank x) T u i (Cell.plain q) eu ei a hu' hi']
 have H:=sourceGeneral_startup_residual φ d hd u i (Cell.plain q) eu ei (labelRank x) (labelRank_pos x) T a x (tagBound x) s t w hu' hi' hs ht hw hw1 (by rw [hq'];exact hq) old
 simp only [hq'] at H
 exact H
#print axioms generalStage_residual_ports
end AtlasD6SourceCell
