import D6SourceGeneralHERead
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts GammaActualKxLane GammaActualKxUnified GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualFixedBasis D6LiteralTapes
open D6Tag1FixedDV D6PhysicalQuotient D6PhysicalMovingInputs GammaActualFixedOneReplay D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
theorem sourceGeneral_startup_residual (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(r:Nat)(hr:0<r)(T:LabelBasis r)(a:Fin 24→PA)(x:Tag)(hLen:x.dH+28≤3*r+10)(s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+D6FormalActualPorts.value φ d (toPort q)*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:D6FormalActualPorts.value φ d (toPort q)≠0)
 (old:∀ S J:K,(S=s∨S=s*w∨S=s*w^2)→(J=t∨J= -t)→OldRows S J x (generalAB r) (fixedStart S J (generalBasis r T) (D6FormalActualPorts.value φ d∘a))):
 let V:=D6FormalActualPorts.value φ d
 let U:=V (toPort u)
 let I0:=V (toPort i)
 let Q:=V (toPort q)
 let N:=normP (generalAB r) (fixedStart U I0 (generalBasis r T) (V∘a))
 let H:=pol φ d (sourceGeneralStartupH x.dH (tagExp x) d u i q eu ei)
 let G:=pol φ d (sourceGeneralStartupG x.dH r (tagExp x) T d u i q eu ei a)
 let E:=pol φ d (sourceGeneralStartupE x.dH r (tagExp x) T d u i q eu ei a)
 N=H*G+C Q*E:=by
 dsimp only
 rw [sourceGeneralStartupH_poly φ d hd u i q eu ei x hu hi,sourceGeneralStartupG_quot φ d hd u i q eu ei r T a x hu hi]
 apply sub_eq_iff_eq_add.mp
 ext k
 rw [coeff_sub,coeff_C_mul,sourceGeneralStartupE_coeff φ d hd u i q eu ei r hr T a x hLen s t w hu hi hs ht hw hw1 hq]
 have he:=actual_fixed_merged_error x (generalAB r) (generalBasis r T) (D6FormalActualPorts.value φ d∘a) k _ _ _ _ _ s t w hu hi hs ht hw hw1 old
 dsimp only at he
 rw [coeff_sub] at he
 rw [←he]
 ring
#print axioms sourceGeneral_startup_residual
end AtlasD6SourceCell
