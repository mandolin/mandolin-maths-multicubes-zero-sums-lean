import D6SourceGeneralGRead
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualKxUnified GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualFixedBasis D6LiteralTapes
open D6Tag1FixedDV D6PhysicalQuotient D6PhysicalMovingInputs GammaActualFixedOneReplay D6PhysicalActualELiteral
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
lemma sourceGeneralStartupH_poly (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(x:Tag)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei)):
 let V:=D6FormalActualPorts.value φ d
 pol φ d (sourceGeneralStartupH x.dH (tagExp x) d u i q eu ei)=prodH x (V (toPort u)) (V (toPort i)):=by
 dsimp only
 ext k
 rw [pol,polyOf_coeff]
 by_cases hk:k<x.dH+1
 · rw [dif_pos hk]
   unfold sourceGeneralStartupH
   simp only [Function.comp_apply]
   rw [readKxPort_value φ d hd,sourceGeneralHcoeff_eval φ d u i q eu ei _ (fun p=>p.ev _ _ _) (scalarPair_ev _ _ _ 0),sourceHGeneral_old_ev φ d hd u i q eu ei x hu hi]
 · rw [dif_neg hk]
   symm
   apply coeff_eq_zero_of_natDegree_lt
   rw [(prodH_sized x (D6FormalActualPorts.value φ d (toPort u)) (D6FormalActualPorts.value φ d (toPort i))).2]
   omega
lemma sourceGeneralNcoeff_outside (φ:A→+*K)(d:Fin 364→A)(u i q eu ei:C0)(r:Nat)(hr:0<r)(T:LabelBasis r)(a:Fin 24→PA)(k:Nat)(hk:3*r+10≤k):
 (sourceGeneralNcoeff r T d u i q eu ei a k).read φ d=scalarPair 0:=by
 rw [sourceGeneralNcoeff,asKx_read,atOrZero_read]
 unfold pairAt
 have H:((sourceNormGeneral r T d u i q eu ei a).map (SourceAtom.read φ d)).length≤k:=by rw [List.length_map,sourceNormGeneral_length r hr];exact hk
 rw [List.getElem?_eq_none H]
 rfl
theorem sourceGeneralStartupE_coeff (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(r:Nat)(hr:0<r)(T:LabelBasis r)(a:Fin 24→PA)(x:Tag)(hLen:x.dH+28≤3*r+10)(s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)(k:Nat):
 let V:=D6FormalActualPorts.value φ d
 let U:=V (toPort u)
 let I0:=V (toPort i)
 let Q:=V (toPort q)
 let EU:=V (toPort eu)
 let EI:=V (toPort ei)
 let N:=nExpr (generalAB r) (generalBasis r T) (V∘a)
 (pol φ d (sourceGeneralStartupE x.dH r (tagExp x) T d u i q eu ei a)).coeff k=
 if k<x.dH then ((actualDV (hExpr x) x.dH (actualTake N (x.dH+28)) 28 k).replay U I0 Q EU EI).e
 else if x.dH+28≤k then ((N k).replay U I0 Q EU EI).e else 0:=by
 dsimp only
 rw [pol,polyOf_coeff]
 by_cases hk:k<3*r+10
 · rw [dif_pos hk]
   unfold sourceGeneralStartupE
   simp only [Function.comp_apply]
   by_cases h:k<x.dH
   · simp only [h,if_true]
     exact congrArg Pair.e (sourceGeneralDV_low_read φ d hd u i q eu ei r T a x s t w hu hi hs ht hw hw1 hq k h)
   · simp only [h,if_false]
     by_cases hh:k<x.dH+28
     · simp [hh,Nat.not_le.mpr hh,value_const]
     · rw [if_neg hh,if_pos (Nat.le_of_not_gt hh)]
       exact congrArg Pair.e (sourceGeneralNcoeff_old φ d hd u i q eu ei r T a s t w hu hi hs ht hw hw1 hq k)
 · rw [dif_neg hk,if_neg (by omega),if_pos (by omega)]
   have h:=sourceGeneralNcoeff_old φ d hd u i q eu ei r T a s t w hu hi hs ht hw hw1 hq k
   rw [sourceGeneralNcoeff_outside φ d u i q eu ei r hr T a k (by omega)] at h
   exact congrArg Pair.e h
#print axioms sourceGeneralStartupH_poly
#print axioms sourceGeneralStartupE_coeff
end AtlasD6SourceCell
