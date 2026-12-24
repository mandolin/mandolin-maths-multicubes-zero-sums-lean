import D6SourceGeneralNormRead
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts GammaActualKxLane GammaActualKxUnified
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
noncomputable def generalPackA (r:Nat)(T:LabelBasis r)(f:Pair K→K)(a:Fin 24→K):K[X]:=
 polyOf (fun j:Fin (r+4)=>f (generalInitialPair r T a ⟨j.val,by omega⟩))
noncomputable def generalPackB (r:Nat)(T:LabelBasis r)(f:Pair K→K)(a:Fin 24→K):K[X]:=
 polyOf (fun j:Fin (r+2)=>f (generalInitialPair r T a ⟨r+4+j.val,by omega⟩))
noncomputable def generalPackC (r:Nat)(T:LabelBasis r)(f:Pair K→K)(a:Fin 24→K):K[X]:=
 polyOf (fun j:Fin r=>f (generalInitialPair r T a ⟨r+4+(r+2)+j.val,by omega⟩))
theorem sourceNormGeneral_eval (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q eu ei:C0)(f:Pair K→K)
 (hs:∀a,f (scalarPair a)=a)(hadd:∀x y,f (plus x y)=f x+f y)(hneg:∀x,f (GammaActualKxLane.neg x)= -f x)
 (hmul:∀x y,f (times (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q)) (D6FormalActualPorts.value φ d (toPort eu)) (D6FormalActualPorts.value φ d (toPort ei)) x y)=f x*f y)
 (a:Fin 24→PA):
 let v:=D6FormalActualPorts.value φ d∘a
 sourceEvalPoly φ d f (sourceNormGeneral r T d u i q eu ei a)=
 GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (generalPackA r T f v) (generalPackB r T f v) (generalPackC r T f v):=by
 unfold sourceEvalPoly
 rw [sourceNormGeneral_read φ d hd]
 unfold generalPairNorm generalPackA generalPackB generalPackC
 rw [pairEvalPoly_nor _ _ _ _ _ f (hs 0) (hs 3) hadd hneg hmul,pairEvalPoly_ofFn f (hs 0),pairEvalPoly_ofFn f (hs 0),pairEvalPoly_ofFn f (hs 0),pairEvalPoly_scalarP f hs]
 unfold GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P GammaFixedActualG2.sourceP
 simp only [map_ofNat]
theorem sourceNormGeneral_actual_ev (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q eu ei:C0)(a:Fin 24→PA)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei)):
 let U:=D6FormalActualPorts.value φ d (toPort u)
 let I0:=D6FormalActualPorts.value φ d (toPort i)
 let Q:=D6FormalActualPorts.value φ d (toPort q)
 let f:=fun p:Pair K=>p.ev U I0 Q
 let v:=D6FormalActualPorts.value φ d∘a
 sourceEvalPoly φ d f (sourceNormGeneral r T d u i q eu ei a)=
 GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (generalPackA r T f v) (generalPackB r T f v) (generalPackC r T f v):=by
 dsimp only
 apply sourceNormGeneral_eval φ d hd
 · exact scalarPair_ev _ _ _
 · intro x y; simp only [Pair.ev,plus,GammaActualKxLane.value_add];ring
 · intro x; simp only [Pair.ev,GammaActualKxLane.neg,GammaActualKxLane.value_neg];ring
 · exact actual_times_pair _ _ _ _ _ hu hi
theorem sourceNormGeneral_actual_low (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(r:Nat)(T:LabelBasis r)(u i q eu ei:C0)(a:Fin 24→PA)(s t:K)(hs:s^3=2)(ht:t^2= -1):
 let f:=fun p:Pair K=>GammaActualKxLane.value s t p.c
 let v:=D6FormalActualPorts.value φ d∘a
 sourceEvalPoly φ d f (sourceNormGeneral r T d u i q eu ei a)=
 GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (generalPackA r T f v) (generalPackB r T f v) (generalPackC r T f v):=by
 dsimp only
 apply sourceNormGeneral_eval φ d hd
 · exact scalarPair_low s t
 · intro x y;exact GammaActualKxLane.value_add s t x.c y.c
 · intro x;exact GammaActualKxLane.value_neg s t x.c
 · intro x y;exact actual_raw_low_embedding s t hs ht x.c y.c
#print axioms sourceNormGeneral_actual_ev
#print axioms sourceNormGeneral_actual_low
end AtlasD6SourceCell
