import D6SourceGeneralLabelGLocal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortOpsMap
open D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
lemma labelPort_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin ((labelRank x+4)+(labelRank x+2)+labelRank x)):
 Local Early (fun d=>generalPort (labelRank x) T d (.localized (u s d)) (.localized (ii s d)) (.plain s.q) (labelAA s x T L d) k):=by
 have hu:Local Early (u s):=u_local _ _ _ _
 have hi:Local Early (ii s):=AtlasD6SourceCell.i_local _ _ _ _
 have hc:=generalTypedStart_local (labelRank x) T (labelAA_local s x T L hX hY hZ) k
 unfold generalPort readKxPort
 apply localCell_port
 exact localCell_val (port_to_localCell hu) (port_to_localCell hi) (localCell_plain Early _) hc.2 _ hc.1
lemma labelD0_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 10):
 Local Before228 (fun d=>D0Tape d s.raw s.q (labelG4 s x T L d) k):=by
 have hv:Local Before228 (fun d=>(lowerLeadInv d s.raw (lead215 (labelG4 s x T L d))).1):=
   (inverse_local 215 (Or.inr (Or.inl rfl):Before228 215) (s.raw 215) (s.raw 216) _ (widen (labelLead_local s x T L hX hY hZ))).1
 have ha:=mul_local (const_local Before228 6) hv
 unfold D0Tape monic9Tape
 split
 · exact (center_local 217 (Or.inr (Or.inr rfl):Before228 217) s.q (s.raw 217) (s.raw 218) _
      _ (mul_local (widen (labelG4_local s x T L hX hY hZ _)) ha)).1
 · exact const_local Before228 1
lemma labelR_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin (2*labelRank x+3)):
 Local Before228 (fun d=>projectionRGeneral d (labelRank x) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) k):=by
 have ha:∀j,Local Early (fun d=>labelA s x T L d j):=fun j=>labelPort_local s x T L hX hY hZ _
 have hb:∀j,Local Early (fun d=>labelB s x T L d j):=fun j=>labelPort_local s x T L hX hY hZ _
 have hc:∀j,Local Early (fun d=>labelC s x T L d j):=fun j=>labelPort_local s x T L hX hY hZ _
 exact widen (add_local (mulTape_local _ _ hb hb k.val) (neg_local (mulTape_local _ _ ha hc k.val)))
theorem labelProj_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j)):
 Local Before228 (labelProj s x T L):=support_det_local 8 _ _ (padded_local _ (labelD0_local s x T L hX hY hZ)) (labelR_local s x T L hX hY hZ)
#print axioms labelProj_local
end
end AtlasD6SourceLabel