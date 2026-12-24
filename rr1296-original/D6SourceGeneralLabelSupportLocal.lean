import D6SourceGeneralLabelAALocal
import D6SourceGeneralLabelBank
import D6CleanActualRoot228
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
lemma labelDX_local (s:Start ℚ)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(j:Fin 4)(k:Fin (width j+1)):Local Early (fun d=>dX s d j k):=fourD_local s.raw s.q s.pts hY hZ j k
lemma labelH0_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(k:Fin (x.dH+1)):
 Local Early (fun d=>labelH0 s x T L d k):=by
 unfold labelH0 labelStage0 sourceGeneralStage
 exact sourceGeneralStartupH_local (port_to_localCell (u_local _ _ _ _)) (port_to_localCell (AtlasD6SourceCell.i_local _ _ _ _)) (localCell_plain Early _) (port_to_localCell (euPort_local _ _ _ _ _)) (port_to_localCell (eiPort_local _ _ _ _ _)) _ _ k
lemma labelH1_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:_):
 Local Early (fun d=>labelH1 s x T L d k):=removeH_local (n:=3) _ _ (labelH0_local s x T L) (labelDX_local s hY hZ 0) k
lemma labelH2_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:_):
 Local Early (fun d=>labelH2 s x T L d k):=removeH_local (n:=3) _ _ (labelH1_local s x T L hY hZ) (labelDX_local s hY hZ 1) k
lemma labelH3_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:_):
 Local Early (fun d=>labelH3 s x T L d k):=removeH_local (n:=6) _ _ (labelH2_local s x T L hY hZ) (labelDX_local s hY hZ 2) k
theorem labelSup_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(j:Fin 4):
 Local Early (labelSup s x T L j):=by
 fin_cases j
 · exact support_det_local 2 _ _ (padded_local _ (labelDX_local s hY hZ 0)) (labelH0_local s x T L)
 · exact support_det_local 2 _ _ (padded_local _ (labelDX_local s hY hZ 1)) (labelH1_local s x T L hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (labelDX_local s hY hZ 2)) (labelH2_local s x T L hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (labelDX_local s hY hZ 3)) (labelH3_local s x T L hY hZ)
#print axioms labelSup_local
end
end AtlasD6SourceLabel