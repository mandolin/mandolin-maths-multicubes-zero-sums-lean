import D6SourceAtlasGamma364
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualNeutral AtlasD6FinalNormalMap AtlasD6Tag1Ungarded
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def actualGamma364_v2 (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 mixedOutActualZ (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1) (gamma364Raw zero v)
theorem actualGamma364_v2_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
 (basis:zero=false→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b x (generalAB (labelRank x)) (fun j=>fixedEval a b (generalBasis (labelRank x) T) j k))
 (v:Fin 364→ℤ):defect (actualGamma364_v2 zero x T L v)=0:=by
 unfold actualGamma364_v2
 apply (mixedOutActualZ_integer_and_valid φ U I W hu hi hw hw' (0:Fin 1) (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1) ?_ (gamma364Raw zero v)).2
 intro i r hq hd hz a b ha hb
 exact general_oldRows_from_basis_columns x T a b
  (value φ (ldActual x T L r)∘labelAA (labelStartQ r) x T L (ldActual x T L r)) (basis hz a b ha hb)
#print axioms gamma364Raw_skip
#print axioms actualGamma364_v2_valid
end
end AtlasD6SourceMultiCRT

