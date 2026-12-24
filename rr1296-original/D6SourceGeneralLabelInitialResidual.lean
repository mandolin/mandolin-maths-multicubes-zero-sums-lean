import D6SourceGeneralLabelActualFold
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality
open AtlasD6ActualFibreInputs AtlasD6ActualInitialResidual AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualLowerProduct AtlasD6ActualStartupSession
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)
def lbActual:Fin 364→ℚ:=labelAllSupport (labelStartQ v) x T L (labelRoot228 (labelStartQ v) x T L (labelRoot215 (labelStartQ v) x T L (late (labelStartQ v) (fun _=>1))))
def ldActual:Fin 364→ℚ:=labelBank (labelStartQ v) x T L
lemma ldActual_eq:ldActual x T L v=AtlasD6ActualStartupSession.dbank (lbActual x T L v) v:=rfl
lemma labelPointX:∀j,DenSupport Early ((labelStartQ v).pts.x j):=fun j=>by change DenSupport Early ((P v).x j);rw [px v j];exact den_const _ _
lemma labelPointY:∀j,DenSupport Early ((labelStartQ v).pts.y j):=fun j=>by change DenSupport Early ((P v).y j);rw [py v j];exact den_const _ _
lemma labelPointZ:∀j,DenSupport Early ((labelStartQ v).pts.z j):=fun j=>by change DenSupport Early ((P v).z j);rw [pz v j];exact den_const _ _
lemma labelRoot181:ldActual x T L v 181=rawQ v 181+rawQ v 182*q v:=by rw [ldActual_eq];exact exact181 (base137 (lbActual x T L v) v) v
lemma labelLower (φ:ℚ→+*K):FourLowerSession φ (ldActual x T L v) (labelStartQ v).raw (labelStartQ v).q (labelStartQ v).pts:=by
 rw [ldActual_eq]
 exact actual_sessionK φ (lbActual x T L v) v
lemma labelSupportRoots (j:Fin 4):
 ldActual x T L v (supportRead j)=(labelStartQ v).raw (supportRead j)*(labelSup (labelStartQ v) x T L j (ldActual x T L v)).num+(labelStartQ v).raw (supportReadNext j)*(labelStartQ v).q:=
 ldp_at_support (labelStartQ v) x T L (labelPointY v) (labelPointZ v) _ j
lemma labelInitialResidual (φ:ℚ→+*K)(hd:∀j,φ (ldActual x T L v j)≠0)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(hq:φ (q v)≠0)
 (hOld:∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (generalAB (labelRank x)) (fixedStart a b (generalBasis (labelRank x) T) (value φ (ldActual x T L v)∘labelAA (labelStartQ v) x T L (ldActual x T L v)))):
 residual φ (ldActual x T L v) (q v)
  (norm3 GammaActualLowerTerminal.P (pol φ (ldActual x T L v) (labelA (labelStartQ v) x T L (ldActual x T L v))) (pol φ (ldActual x T L v) (labelB (labelStartQ v) x T L (ldActual x T L v))) (pol φ (ldActual x T L v) (labelC (labelStartQ v) x T L (ldActual x T L v))))
  (labelStage0 (labelStartQ v) x T L (ldActual x T L v)):=by
 let d:=ldActual x T L v
 let s:=labelStartQ v
 have hd0:∀j,φ (AtlasD6ActualStartupSession.dbank (lbActual x T L v) v j)≠0:=by rw [←ldActual_eq];exact hd
 have hE:=actualErrors φ (lbActual x T L v) v hd0
 have hU:value φ d (u s d)^3=2+φ (q v)*value φ d (eu s d):=by simpa only [d,s,u,eu,labelStartQ,value_const,←ldActual_eq x T L v] using hE.1
 have hI:value φ d (ii s d)^2= -1+φ (q v)*value φ d (ei s d):=by simpa only [d,s,ii,ei,labelStartQ,value_const,←ldActual_eq x T L v] using hE.2
 exact generalStage_residual_ports φ d hd (.localized (u s d)) (.localized (ii s d)) (.localized (eu s d)) (.localized (ei s d)) (q v) x T (labelAA s x T L d) U I W hU hI hu hi hw hw' hq hOld
#print axioms labelLower
#print axioms labelSupportRoots
#print axioms labelInitialResidual
end
end AtlasD6SourceLabel