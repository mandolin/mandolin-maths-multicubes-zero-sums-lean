import D6SourceGeneralOldEv
import D6SourceGeneralStage
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualKxUnified GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualFixedBasis GammaActualFixedOneReplay
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
lemma sourceGeneralHcoeff_eval (φ:A→+*K)(d:Fin 364→A)(u i q eu ei:C0)(exp:Fin 9→Nat)(f:Pair K→K)(hz:f (scalarPair 0)=0)(k:Nat):
 f ((sourceGeneralHcoeff exp d u i q eu ei k).read φ d)=(sourceEvalPoly φ d f (sourceHGeneral d u i q eu ei exp)).coeff k:=by
 rw [sourceGeneralHcoeff,asKx_read,atOrZero_read,pairAt_coeff f hz]
 rfl
lemma sourceGeneralNcoeff_eval (φ:A→+*K)(d:Fin 364→A)(u i q eu ei:C0)(r:Nat)(T:LabelBasis r)(a:Fin 24→PA)(f:Pair K→K)(hz:f (scalarPair 0)=0)(k:Nat):
 f ((sourceGeneralNcoeff r T d u i q eu ei a k).read φ d)=(sourceEvalPoly φ d f (sourceNormGeneral r T d u i q eu ei a)).coeff k:=by
 rw [sourceGeneralNcoeff,asKx_read,atOrZero_read,pairAt_coeff f hz]
 rfl
theorem sourceGeneralHcoeff_old (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(x:Tag)(s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)(k:Nat):
 let V:=D6FormalActualPorts.value φ d
 (sourceGeneralHcoeff (tagExp x) d u i q eu ei k).read φ d=
 (hExpr x k).replay (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)):=by
 dsimp only
 apply pair_equal_by_six_and_ev _ _ s t w _ _ _ hs ht hw hw1 hq
 · intro j l
   let S:=s*w^j.val
   let T:=(-1:K)^l.val*t
   have hS:S^3=2:=by dsimp [S];rw [mul_pow,hs,←pow_mul,Nat.mul_comm j.val 3,pow_mul,hw,one_pow,mul_one]
   have hT:T^2= -1:=by dsimp [T];rw [mul_pow,ht,←pow_mul,Nat.mul_comm l.val 2,pow_mul];norm_num
   change GammaActualKxLane.value S T ((sourceGeneralHcoeff (tagExp x) d u i q eu ei k).read φ d).c=_
   rw [sourceGeneralHcoeff_eval φ d u i q eu ei _ (fun p=>GammaActualKxLane.value S T p.c) (scalarPair_low S T 0),sourceHGeneral_old_low φ d hd u i q eu ei x S T hS hT,actual_all_replayed_low _ _ _ _ _ S T hS hT]
   exact ((eval_h_actual x S T (D6FormalActualPorts.value φ d (toPort q))).2 hT k).symm
 · rw [sourceGeneralHcoeff_eval φ d u i q eu ei _ (fun p=>p.ev (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q))) (scalarPair_ev _ _ _ 0),sourceHGeneral_old_ev φ d hd u i q eu ei x hu hi,actual_all_replayed_at_q _ _ _ _ _ hu hi]
   exact ((eval_h_actual x _ _ _).1 k).symm
theorem sourceGeneralNcoeff_old (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(r:Nat)(T:LabelBasis r)(a:Fin 24→PA)(s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)(k:Nat):
 let V:=D6FormalActualPorts.value φ d
 (sourceGeneralNcoeff r T d u i q eu ei a k).read φ d=
 (nExpr (generalAB r) (generalBasis r T) (V∘a) k).replay (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)):=by
 dsimp only
 apply pair_equal_by_six_and_ev _ _ s t w _ _ _ hs ht hw hw1 hq
 · intro j l
   let S:=s*w^j.val
   let J:=(-1:K)^l.val*t
   have hS:S^3=2:=by dsimp [S];rw [mul_pow,hs,←pow_mul,Nat.mul_comm j.val 3,pow_mul,hw,one_pow,mul_one]
   have hJ:J^2= -1:=by dsimp [J];rw [mul_pow,ht,←pow_mul,Nat.mul_comm l.val 2,pow_mul];norm_num
   change GammaActualKxLane.value S J ((sourceGeneralNcoeff r T d u i q eu ei a k).read φ d).c=_
   rw [sourceGeneralNcoeff_eval φ d u i q eu ei r T a (fun p=>GammaActualKxLane.value S J p.c) (scalarPair_low S J 0),sourceNormGeneral_old_low φ d hd r T u i q eu ei a S J hS hJ,actual_all_replayed_low _ _ _ _ _ S J hS hJ]
   exact ((eval_norm_actual (generalAB r) (generalBasis r T) (D6FormalActualPorts.value φ d∘a) S J (D6FormalActualPorts.value φ d (toPort q))).2 k).symm
 · rw [sourceGeneralNcoeff_eval φ d u i q eu ei r T a (fun p=>p.ev (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i)) (D6FormalActualPorts.value φ d (toPort q))) (scalarPair_ev _ _ _ 0),sourceNormGeneral_old_ev φ d hd r T u i q eu ei a hu hi,actual_all_replayed_at_q _ _ _ _ _ hu hi]
   exact ((eval_norm_actual (generalAB r) (generalBasis r T) (D6FormalActualPorts.value φ d∘a) _ _ _).1 k).symm
#print axioms sourceGeneralHcoeff_old
#print axioms sourceGeneralNcoeff_old
end AtlasD6SourceCell
