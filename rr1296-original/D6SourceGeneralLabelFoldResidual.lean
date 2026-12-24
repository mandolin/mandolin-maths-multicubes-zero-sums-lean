import D6SourceGeneralLabelLegal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6ActualLowerSession AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)
local notation "S" => labelStartQ v
local notation "D" => ldActual x T L v
def LabelOld (φ:ℚ→+*K)(U I W:K):Prop:=∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (generalAB (labelRank x)) (fixedStart a b (generalBasis (labelRank x) T) (value φ D∘labelAA S x T L D))
theorem labelFoldResidual (φ:ℚ→+*K)(hd:∀j,φ (D j)≠0)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(hq:φ (q v)≠0)(old:LabelOld x T L v φ U I W):
 residual φ D (q v) (labelNorm S x T L D φ) (labelFold S x T L D):=by
 have h0:residual φ D (q v) (labelNorm S x T L D φ) (labelStage0 S x T L D):=labelInitialResidual x T L v φ hd U I W hu hi hw hw' hq old
 have h1:residual φ D (q v) (labelNorm S x T L D φ) (labelS1 S x T L D):=useFibre_preserves φ D hd (q v) _ _ _ h0 (labelLegal0 x T L v φ hd)
 have h2:residual φ D (q v) (labelNorm S x T L D φ) (labelS2 S x T L D):=useFibre_preserves φ D hd (q v) _ _ _ h1 (labelLegal1 x T L v φ hd)
 have h3:residual φ D (q v) (labelNorm S x T L D φ) (labelS3 S x T L D):=useFibre_preserves φ D hd (q v) _ _ _ h2 (labelLegal2 x T L v φ hd)
 exact useFibre_preserves φ D hd (q v) _ _ _ h3 (labelLegal3 x T L v φ hd)
#print axioms labelFoldResidual
end
end AtlasD6SourceLabel