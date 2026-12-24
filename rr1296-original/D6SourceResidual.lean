import D6SourceStartupRead
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualFixedBasis GammaActualKxLane GammaActualKxUnified GammaActualIntegralFixedHandoff GammaActualFixedOneReplay D6Tag1ActualBasis D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
def sourceStartupStage (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PT):Stage A 7 28 34:=
 ⟨sourceStartupH d u i q eu ei,sourceStartupG d u i q eu ei a,sourceStartupE d u i q eu ei a⟩
theorem sourceStartup_residual (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(up ip qp eup eip:C0)(a:Fin 24→PT)
 (s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort up))^3=2+D6FormalActualPorts.value φ d (toPort qp)*D6FormalActualPorts.value φ d (toPort eup))
 (hi:(D6FormalActualPorts.value φ d (toPort ip))^2= -1+D6FormalActualPorts.value φ d (toPort qp)*D6FormalActualPorts.value φ d (toPort eip))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort qp)≠0):
 let V:=D6FormalActualPorts.value φ d
 let N:=normP D6Tag1G8.ab (fixedStart (V (toPort up)) (V (toPort ip)) sourceBasis (V∘a))
 N=pol φ d (sourceStartupH d up ip qp eup eip)*pol φ d (sourceStartupG d up ip qp eup eip a)+
 C (V (toPort qp))*pol φ d (sourceStartupE d up ip qp eup eip a) ∧
 (pol φ d (sourceStartupG d up ip qp eup eip a)).natDegree≤27:=by
 have h:=sourceStartup_ports_read φ d hd up ip qp eup eip a s t w hu hi hs ht hw hw1 hq
 have old:=D6Tag1ProductionStartup.actual_tag1_startup (D6FormalActualPorts.value φ d∘a) _ _ _ _ _ s t w hu hi hs ht hw hw1
 dsimp only at h old ⊢
 rw [h.1,h.2.1,h.2.2]
 exact old
theorem sourceStartup_stage_residual (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(up ip eup eip:C0)(q:A)(a:Fin 24→PT)
 (s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort up))^3=2+φ q*D6FormalActualPorts.value φ d (toPort eup))
 (hi:(D6FormalActualPorts.value φ d (toPort ip))^2= -1+φ q*D6FormalActualPorts.value φ d (toPort eip))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:φ q≠0):
 let V:=D6FormalActualPorts.value φ d
 let N:=normP D6Tag1G8.ab (fixedStart (V (toPort up)) (V (toPort ip)) sourceBasis (V∘a))
 residual φ d q N (sourceStartupStage d up ip (.plain q) eup eip a):=by
 have hu':(D6FormalActualPorts.value φ d (toPort up))^3=2+D6FormalActualPorts.value φ d (toPort (.plain q: C0))*D6FormalActualPorts.value φ d (toPort eup):=by simpa [toPort_plain,value_const] using hu
 have hi':(D6FormalActualPorts.value φ d (toPort ip))^2= -1+D6FormalActualPorts.value φ d (toPort (.plain q:C0))*D6FormalActualPorts.value φ d (toPort eip):=by simpa [toPort_plain,value_const] using hi
 have hq':D6FormalActualPorts.value φ d (toPort (.plain q:C0))≠0:=by simpa [toPort_plain,value_const] using hq
 have h:=(sourceStartup_residual φ d hd up ip (.plain q) eup eip a s t w hu' hi' hs ht hw hw1 hq').1
 simpa [D6Tag1PhysicalOrchestration.residual,sourceStartupStage,toPort_plain,value_const] using h
#print axioms sourceStartup_residual
#print axioms sourceStartup_stage_residual
end AtlasD6SourceCell