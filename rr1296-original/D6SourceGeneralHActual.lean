import D6SourceBlockEval
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualKxUnified
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
noncomputable def scaledH (u i:K)(exp:Fin 9→Nat):K[X]:=((List.finRange 9).map (fun j=>(scaledBlockPoly u i j)^(exp j))).prod
theorem sourceHGeneral_scaled (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(f:Pair K→K)
 (hs:∀a,f (scalarPair a)=a)(hadd:∀x y,f (plus x y)=f x+f y)
 (hmul:∀x y,f (times (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) x y)=f x*f y)
 (U I0:K)(hf:∀a b c e:Int,f (quadPair a b c e)=(a:K)+b*U+c*U^2+e*I0)(exp:Fin 9→Nat):
 sourceEvalPoly φ d f (sourceHGeneral d u i q eu ei exp)=scaledH U I0 exp:=by
 rw [sourceHGeneral_eval φ d hd u i q eu ei f hs hadd hmul]
 unfold scaledH
 congr 1
 apply List.map_congr_left
 intro j _
 rw [sourceBlock_eval φ d f U I0 hf]
theorem sourceHGeneral_actual_ev (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)
 (exp:Fin 9→Nat)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei)):
 let U:=D6FormalActualPorts.value φ d (toPort u)
 let I0:=D6FormalActualPorts.value φ d (toPort i)
 let Q:=D6FormalActualPorts.value φ d (toPort q)
 sourceEvalPoly φ d (fun p=>p.ev U I0 Q) (sourceHGeneral d u i q eu ei exp)=scaledH U I0 exp:=by
 dsimp only
 apply sourceHGeneral_scaled φ d hd
 · exact scalarPair_ev _ _ _
 · intro x y; simp only [Pair.ev,plus,GammaActualKxLane.value_add];ring
 · exact actual_times_pair _ _ _ _ _ hu hi
 · exact quadPair_ev _ _ _
theorem sourceHGeneral_actual_low (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)
 (exp:Fin 9→Nat)(s t:K)(hs:s^3=2)(ht:t^2= -1):
 sourceEvalPoly φ d (fun p=>GammaActualKxLane.value s t p.c) (sourceHGeneral d u i q eu ei exp)=scaledH s t exp:=by
 apply sourceHGeneral_scaled φ d hd
 · exact scalarPair_low s t
 · intro x y;exact GammaActualKxLane.value_add s t x.c y.c
 · intro x y;exact actual_raw_low_embedding s t hs ht x.c y.c
 · exact quadPair_low s t
#print axioms sourceHGeneral_actual_ev
#print axioms sourceHGeneral_actual_low
end AtlasD6SourceCell
