import D6SourceGeneralLabelWeightedGamma
import RR1296D4B2GeneralLabelBasisColumns
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell RR1296D4B2GeneralLabelBasisColumns AtlasD6ActualLowerSession AtlasD6GammaRawFirst
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts
noncomputable section
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
theorem label_weighted_actual383_basis_certificate {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(negate sg:Bool)(k:Nat)
 (basis:∀ a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b x (generalAB (labelRank x)) (fun j=>fixedEval a b (generalBasis (labelRank x) T) j k))
 (r:Fin 383→ℤ):sumCube (labelWeightedActual383 x T L negate sg k r)=0:=by
 apply label_weighted_actual383_conditional x T L φ U I W hu hi hw hw' negate sg k
 intro v hq hd a b ha hb
 exact general_oldRows_from_basis_columns x T a b (value φ (ldActual x T L v)∘labelAA (labelStartQ v) x T L (ldActual x T L v)) (basis a b ha hb)
#print axioms label_weighted_actual383_basis_certificate
end
end AtlasD6SourceLabel