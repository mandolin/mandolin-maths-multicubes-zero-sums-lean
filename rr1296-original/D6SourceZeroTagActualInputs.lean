import D6SourceZeroTagActualFold
import D6SourceZeroTagBankSame
import D6SourceZeroTagFoldResidual
import D6SourceGeneralLabelInitialResidual
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality
open AtlasD6ActualFibreInputs AtlasD6ActualInitialResidual AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualLowerProduct AtlasD6ActualStartupSession
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (v:Fin 364→ℤ)
def zbActual:Fin 364→ℚ:=zeroAllSupport (labelStartQ v) (zeroRoot228 (labelStartQ v) (zeroRoot215 (labelStartQ v) (late (labelStartQ v) (fun _=>1))))
def zdActual:Fin 364→ℚ:=zeroBank (labelStartQ v)
lemma zdActual_eq:zdActual v=AtlasD6ActualStartupSession.dbank (zbActual v) v:=rfl
lemma zeroRoot181:zdActual v 181=rawQ v 181+rawQ v 182*q v:=by rw [zdActual_eq];exact exact181 (base137 (zbActual v) v) v
lemma zeroLower (φ:ℚ→+*K):FourLowerSession φ (zdActual v) (labelStartQ v).raw (labelStartQ v).q (labelStartQ v).pts:=by
 rw [zdActual_eq]
 exact actual_sessionK φ (zbActual v) v
lemma zeroSupportRoots (j:Fin 4):
 zdActual v (supportRead j)=(labelStartQ v).raw (supportRead j)*(zeroSup (labelStartQ v) j (zdActual v)).num+(labelStartQ v).raw (supportReadNext j)*(labelStartQ v).q:=
 zdp_at_support (labelStartQ v) (labelPointY v) (labelPointZ v) _ j
theorem zeroActualFoldResidual (φ:ℚ→+*K)(hd:∀j,φ (zdActual v j)≠0):
 residual φ (zdActual v) (q v) (zeroFieldNorm (labelStartQ v) (zdActual v) φ) (zeroFold (labelStartQ v) (zdActual v)):=by
 let s:=labelStartQ v
 let d:=zdActual v
 apply zeroFoldResidual s d φ hd (zeroLower v φ) (zeroRoot181 v)
 · exact zeroSupportRoots v 0
 · rw [zeroS1H]
   exact zeroSupportRoots v 1
 · rw [zeroS2H]
   exact zeroSupportRoots v 2
 · rw [zeroS3H]
   exact zeroSupportRoots v 3
#print axioms zeroActualFoldResidual
end
end AtlasD6SourceLabel
