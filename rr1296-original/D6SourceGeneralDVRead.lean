import D6SourceGeneralCoeffOld
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualFixedOneReplay
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
theorem sourceGeneralDV_low_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(r:Nat)(T:LabelBasis r)(a:Fin 24→PA)(x:Tag)(s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)(k:Nat)(hk:k<x.dH):
 let V:=D6FormalActualPorts.value φ d
 (sourceGeneralDV x.dH r (tagExp x) T d u i q eu ei a k).read φ d=
 (actualDV (hExpr x) x.dH (actualTake (nExpr (generalAB r) (generalBasis r T) (V∘a)) (x.dH+28)) 28 k).replay
 (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)):=by
 exact sourceKxDV_ordered_read φ d hd u i q eu ei _ _ _ _ x.dH 28
  (fun j _=>sourceGeneralHcoeff_old φ d hd u i q eu ei x s t w hu hi hs ht hw hw1 hq j)
  (fun j hj=>by simpa only [actualTake,if_pos hj] using sourceGeneralNcoeff_old φ d hd u i q eu ei r T a s t w hu hi hs ht hw hw1 hq j) k hk
#print axioms sourceGeneralDV_low_read
end AtlasD6SourceCell
