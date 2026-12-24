import D6SourceZeroTagSupport
import D6SourceGeneralLabelSupportLocal
import D6SourceGeneralLabelBank
import D6CleanActualRoot228
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
lemma zeroH0_local (s:Start ℚ)(k:Fin 1):
 Local Early (fun d=>zeroH0 s d k):=by
 change Local Early (fun _=>pConst (1:ℚ))
 exact const_local Early 1
lemma zeroH1_local (s:Start ℚ)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:_):
 Local Early (fun d=>zeroH1 s d k):=removeH_local (n:=3) _ _ (zeroH0_local s) (labelDX_local s hY hZ 0) k
lemma zeroH2_local (s:Start ℚ)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:_):
 Local Early (fun d=>zeroH2 s d k):=removeH_local (n:=3) _ _ (zeroH1_local s hY hZ) (labelDX_local s hY hZ 1) k
lemma zeroH3_local (s:Start ℚ)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:_):
 Local Early (fun d=>zeroH3 s d k):=removeH_local (n:=6) _ _ (zeroH2_local s hY hZ) (labelDX_local s hY hZ 2) k
theorem zeroSup_local (s:Start ℚ)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(j:Fin 4):
 Local Early (zeroSup s j):=by
 fin_cases j
 · exact support_det_local 2 _ _ (padded_local _ (labelDX_local s hY hZ 0)) (zeroH0_local s)
 · exact support_det_local 2 _ _ (padded_local _ (labelDX_local s hY hZ 1)) (zeroH1_local s hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (labelDX_local s hY hZ 2)) (zeroH2_local s hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (labelDX_local s hY hZ 3)) (zeroH3_local s hY hZ)
#print axioms zeroSup_local
end
end AtlasD6SourceLabel
