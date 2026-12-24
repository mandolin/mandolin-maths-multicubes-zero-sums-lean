import D6SourceMultiIntegerAllRaw
import D6SourceMultiActualRawCursorPad
import D6SourceGeneralLabelWeightedBasis383
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6GammaTag1Late AtlasD6GammaRawFirst
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
variable {m:Nat}{K:Type*}[Field K][CharZero K]
def fixedMultiActual (x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(r:Fin (fixedActualSize m)→ℤ):Fin 5→ℤ:=
 late19 (multiOutActualZ x T L negate sg wt (actualRawPad r)) (actualLateRaw r)
theorem fixedMultiActual_allRaw_basis (φ:ℚ→+*K)(U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (i0:Fin m)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (basis:∀i (a b:K),(a=U∨a=U*W∨a=U*W^2)→(b=Ii∨b= -Ii)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (r:Fin (fixedActualSize m)→ℤ):sumCube (fixedMultiActual x T L negate sg wt r)=0:=by
 apply multiOutActualZ_late19 φ U Ii W hu hi hw hw' i0 x T L negate sg wt
 intro i v hq hd a b ha hb
 exact general_oldRows_from_basis_columns (x i) (T i) a b
  (value φ (ldActual (x i) (T i) (L i) v)∘labelAA (labelStartQ v) (x i) (T i) (L i) (ldActual (x i) (T i) (L i) v)) (basis i a b ha hb)
#print axioms fixedMultiActual_allRaw_basis
end
end AtlasD6SourceMultiCRT
