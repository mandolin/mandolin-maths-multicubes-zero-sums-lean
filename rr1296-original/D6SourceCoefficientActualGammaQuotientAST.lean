import D6SourceCoefficientActualStartupQuotientExtract
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6Tag1Ungarded
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def gammaWithQuotientStartup (t:EvalTree)(s:Start (AdjoinRoot t.poly))(zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(e:ℤ)(he:e∈t.points):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let r:=gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)
 mixedOutFromStarts (fun _:Fin 1=>mapStart (quotientEval t e he) s) (fun j=>r (Sum.inr j))
 (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1)
attribute [local irreducible] mixedOutFromStarts actualStartupAST
theorem gammaWithQuotientStartup_eq (t:EvalTree)(zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(e:ℤ)(he:e∈t.points):
 gammaWithQuotientStartup t (extractStartI t (actualStartupAST t zero v)) zero x T L v e he=
 actualGamma364_v2 zero x T L (D6AtlasNeutralActual.splice atlasBase v e):=by
 unfold gammaWithQuotientStartup
 rw [actualStartupAST_extract,startupQuotientI_eval]
 exact gammaFromStartupLine_eval zero x T L v e
#print axioms gammaWithQuotientStartup_eq
end
end AtlasD6SourceMultiCRT

