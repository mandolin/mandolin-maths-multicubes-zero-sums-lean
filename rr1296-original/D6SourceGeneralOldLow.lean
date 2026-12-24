import D6SourceGeneralAB
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualFixedBasis
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
theorem sourceHGeneral_old_low (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(x:Tag)(s t:K)(hs:s^3=2)(ht:t^2= -1):
 sourceEvalPoly φ d (fun p=>GammaActualKxLane.value s t p.c) (sourceHGeneral d u i q eu ei (tagExp x))=x.H s t:=by
 rw [sourceHGeneral_actual_low φ d hd u i q eu ei _ s t hs ht,scaledH_tag,exactH_eq_prodH x s t ht]
theorem sourceNormGeneral_old_low (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q eu ei:C0)(a:Fin 24→PA)(s t:K)(hs:s^3=2)(ht:t^2= -1):
 let v:=D6FormalActualPorts.value φ d∘a
 sourceEvalPoly φ d (fun p=>GammaActualKxLane.value s t p.c) (sourceNormGeneral r T d u i q eu ei a)=
 normP (generalAB r) (fixedStart s t (generalBasis r T) v):=by
 rw [sourceNormGeneral_actual_low φ d hd r T u i q eu ei a s t hs ht]
 dsimp only
 obtain ⟨h0,h1,h2⟩:=generalPack_old r T (D6FormalActualPorts.value φ d∘a) (fun p=>GammaActualKxLane.value s t p.c) s t (generalInitialPair_low r T _ s t)
 rw [h0,h1,h2]
 unfold normP GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP
 simp only [map_ofNat] <;> ring
theorem sourceGeneral_old_trim_and_tail_low (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q eu ei:C0)(a:Fin 24→PA)(x:Tag)(s t:K)(hs:s^3=2)(ht:t^2= -1)
 (old:OldRows s t x (generalAB r) (fixedStart s t (generalBasis r T) (D6FormalActualPorts.value φ d∘a))):
 let f:=fun p:Pair K=>GammaActualKxLane.value s t p.c
 let H:=sourceEvalPoly φ d f (sourceHGeneral d u i q eu ei (tagExp x))
 let N:=sourceEvalPoly φ d f (sourceNormGeneral r T d u i q eu ei a)
 (GammaFixedActualG2.trim N (x.dH+28))%ₘ H=0 ∧ N-GammaFixedActualG2.trim N (x.dH+28)=0:=by
 dsimp only
 rw [sourceHGeneral_old_low φ d hd u i q eu ei x s t hs ht,sourceNormGeneral_old_low φ d hd r T u i q eu ei a s t hs ht]
 let c:=fixedStart s t (generalBasis r T) (D6FormalActualPorts.value φ d∘a)
 have hm:(x.H s t).Monic:=by rw [exactH_eq_prodH x s t ht];exact (prodH_sized x s t).1
 have h:=actual_Fixed_start_from_master (RingHom.id K) (normP (generalAB r) c) (x.H s t) hm s t hs ht x (generalAB r) c old (by rw [Polynomial.map_id];rfl) (by rw [Polynomial.map_id])
 simpa only [Polynomial.map_id] using h
#print axioms sourceGeneral_old_trim_and_tail_low
end AtlasD6SourceCell
