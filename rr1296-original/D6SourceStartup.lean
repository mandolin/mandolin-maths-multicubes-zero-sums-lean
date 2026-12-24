import D6SourceNormTag
import D6SourceHExpr
import D6SourceKxOrder
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualFixedBasis GammaActualKxLane GammaActualKxUnified GammaActualIntegralFixedHandoff D6Tag1ActualBasis GammaActualFixedOneReplay
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
def sourceHcoeff (d:Fin 364→A)(u i q eu ei:C0)(k:Nat):KP:=(atOrZero (sourceH0 d u i q eu ei) k).asKx
def sourceNcoeff (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PT)(k:Nat):KP:=(atOrZero (sourceNorm0 d u i q eu ei a) k).asKx
theorem sourceHcoeff_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)
 (s t w:K)(hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)(k:Nat):
 let V:=D6FormalActualPorts.value φ d
 (sourceHcoeff d u i q eu ei k).read φ d=
 (hExpr D6PhysicalTag1.tag1 k).replay (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)):=by
 dsimp only
 rw [sourceHcoeff,asKx_read,atOrZero_read,sourceH0_read φ d hd]
 exact pairH0_sameExpr _ _ _ _ _ s t w hu hi hs ht hw hw1 hq k
theorem sourceNcoeff_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(a:Fin 24→PT)
 (s t w:K)(hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)(k:Nat):
 let V:=D6FormalActualPorts.value φ d
 (sourceNcoeff d u i q eu ei a k).read φ d=
 (nExpr D6Tag1G8.ab sourceBasis (V∘a) k).replay (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)):=by
 dsimp only
 rw [sourceNcoeff,asKx_read,atOrZero_read,sourceNorm0_read φ d hd]
 exact pairNorm0_sameExpr _ _ _ _ _ s t w hu hi hs ht hw hw1 hq _ k
def sourceStartupDV (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PT)(k:Nat):KP:=
 sourceKxDV d u i q eu ei (sourceHcoeff d u i q eu ei) (sourceNcoeff d u i q eu ei a) 6 28 k
theorem sourceStartupDV_low_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(a:Fin 24→PT)
 (s t w:K)(hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)(k:Nat)(hk:k<6):
 let V:=D6FormalActualPorts.value φ d
 (sourceStartupDV d u i q eu ei a k).read φ d=
 (actualDV (hExpr D6PhysicalTag1.tag1) 6 (actualTake (nExpr D6Tag1G8.ab sourceBasis (V∘a)) 34) 28 k).replay
 (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)):=by
 exact sourceKxDV_ordered_read φ d hd u i q eu ei _ _ _ _ 6 28
  (fun j _=>sourceHcoeff_read φ d hd u i q eu ei s t w hu hi hs ht hw hw1 hq j)
  (fun j hj=>by simpa only [actualTake,if_pos (show j<34 by omega)] using sourceNcoeff_read φ d hd u i q eu ei a s t w hu hi hs ht hw hw1 hq j) k hk
#print axioms sourceNcoeff_read
#print axioms sourceStartupDV_low_read
end AtlasD6SourceCell