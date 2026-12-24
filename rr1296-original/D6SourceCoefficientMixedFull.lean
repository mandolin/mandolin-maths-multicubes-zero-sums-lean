import D6SourceCoefficientPointE
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
theorem mixedSource_actual_integralCoeffs {m:Nat}
 (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 ∃o:MultiPI m×MultiPI m×MultiPI m×MultiPI m×MultiPI m,
 tupleMap coefficientCast o=mixedOutSourceP z x T L negate sg wt:=by
 obtain ⟨s,hs⟩:=actualStartup_all22
 exact mixedCoefficientLift_single_start s hs z x T L negate sg wt
#print axioms mixedSource_actual_integralCoeffs
end
end AtlasD6SourceMultiCRT

