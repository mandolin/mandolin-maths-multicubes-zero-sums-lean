import D6SourceGeneralLabelSupportLocal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortOpsMap
open D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
lemma labelG0_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 28):
 Local Early (fun d=>labelG0 s x T L d k):=by
 unfold labelG0 labelStage0 sourceGeneralStage
 have hu:Local Early (u s):=u_local _ _ _ _
 have hi:Local Early (ii s):=AtlasD6SourceCell.i_local _ _ _ _
 have he:Local Early (eu s):=euPort_local _ _ _ _ _
 have hf:Local Early (ei s):=eiPort_local _ _ _ _ _
 exact sourceGeneralStartupG_local (port_to_localCell hu) (port_to_localCell hi) (localCell_plain Early _) (port_to_localCell he) (port_to_localCell hf) _ _ _ _ (labelAA_local s x T L hX hY hZ) k
lemma labelG1_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 25):
 Local Early (fun d=>labelG1 s x T L d k):=quot_local (n:=3) _ _ (padded_local _ (labelDX_local s hY hZ 0)) (labelG0_local s x T L hX hY hZ) k
lemma labelG2_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 22):
 Local Early (fun d=>labelG2 s x T L d k):=quot_local (n:=3) _ _ (padded_local _ (labelDX_local s hY hZ 1)) (labelG1_local s x T L hX hY hZ) k
lemma labelG3_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 16):
 Local Early (fun d=>labelG3 s x T L d k):=quot_local (n:=6) _ _ (padded_local _ (labelDX_local s hY hZ 2)) (labelG2_local s x T L hX hY hZ) k
theorem labelG4_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 10):
 Local Early (fun d=>labelG4 s x T L d k):=quot_local (n:=6) _ _ (padded_local _ (labelDX_local s hY hZ 3)) (labelG3_local s x T L hX hY hZ) k
theorem labelLead_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j)):
 Local Early (fun d=>lead215 (labelG4 s x T L d)):=mul_local (const_local Early 6) (labelG4_local s x T L hX hY hZ 9)
#print axioms labelLead_local
end
end AtlasD6SourceLabel