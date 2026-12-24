import RR1296D4B2GenericOldRowsLinear
namespace RR1296D4B2GeneralLabelBasisColumns
open Polynomial Matrix D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualAllFixedNat GammaActualFixedStartJoined GammaActualActiveFloor AtlasD6SourceCell RR1296D4B2GenericOldRowsLinear
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1200000
lemma general_oldRows_from_basis_columns (x:Tag)(T:LabelBasis (labelRank x))(s t:K)(a:Fin 24→K)
 (h:∀k,OldRows s t x (generalAB (labelRank x)) (fun j=>fixedEval s t (generalBasis (labelRank x) T) j k)):
 OldRows s t x (generalAB (labelRank x)) (fixedStart s t (generalBasis (labelRank x) T) a):=by
 rw [actual_Fixed_eval_eq_start]
 exact OldRows_matrix_mulVec s t x _ _ a h
variable {A:Type*}[CommRing A][Nontrivial A][DecidableEq A]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
theorem generalStage_residual_columns (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i eu ei:C0)(q:A)(x:Tag)(T:LabelBasis (labelRank x))(a:Fin 24→PT)(s t w:K)
 (hu:(D6FormalActualPorts.value φ d (toPort u))^3=2+φ q*D6FormalActualPorts.value φ d (toPort eu))
 (hi:(D6FormalActualPorts.value φ d (toPort i))^2= -1+φ q*D6FormalActualPorts.value φ d (toPort ei))
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:φ q≠0)
 (old:∀ S J:K,(S=s∨S=s*w∨S=s*w^2)→(J=t∨J= -t)→∀k,OldRows S J x (generalAB (labelRank x)) (fun j=>fixedEval S J (generalBasis (labelRank x) T) j k)):
 let r:=labelRank x
 let qC:=Cell.plain q
 let A0:=generalPortA r T d u i qC a
 let B0:=generalPortB r T d u i qC a
 let C0':=generalPortC r T d u i qC a
 D6Tag1PhysicalOrchestration.residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d A0) (pol φ d B0) (pol φ d C0')) (sourceGeneralStage x.dH r (tagExp x) T d u i qC eu ei a):=by
 apply generalStage_residual_ports φ d hd u i eu ei q x T a s t w hu hi hs ht hw hw1 hq
 intro S J hS hJ
 exact general_oldRows_from_basis_columns x T S J (D6FormalActualPorts.value φ d∘a) (old S J hS hJ)
#print axioms generalStage_residual_columns
end RR1296D4B2GeneralLabelBasisColumns
