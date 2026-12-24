import D6SourceGeneralLabelStart
import D6SourceGeneralStartupLocal
import D6LabelLocal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6InitialHLocality AtlasD6SourceCell AtlasD6PortLocality AtlasD6BasisLocality AtlasD6ProjectedLocality AtlasD6SupportLocality AtlasD6PrimitiveLocality AtlasD6AdjLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6FourCoeffLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6LiteralAdjMV D6Tag1CenteredPhysical D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1PhysicalVmat D6ActualProjectedTagOne D6ActualVmat Matrix GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
theorem labelU_local (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
 (hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(j:Fin 4)(k:Fin (width j)):
 Local Early (fun d=>labelU s x T L d j k):=by
 have hu:Local Early (u s):=u_local s.raw s.q s.b s.bU
 have hi:Local Early (ii s):=i_local s.raw s.q s.b s.bI
 have hb (r:Fin ((labelRank x+4)+(labelRank x+2)+labelRank x))(c:Fin 24):
   Local Early (fun d=>basisEvalGeneral d (labelRank x) T (u s d) (ii s d) r c):=by
   unfold basisEvalGeneral
   apply ofFn_fold_local
   intro j
   dsimp only
   by_cases h:T r c j=0
   · simpa only [if_pos h] using const_local (A:=ℚ) Early 0
   · simpa only [if_neg h] using mul_local (const_local Early (T r c j:ℚ)) (sourceUS_local _ _ hu hi j)
 have hm (r:Fin 18)(c:Fin ((labelRank x+4)+(labelRank x+2)+labelRank x)):
   Local Early (fun d=>physicalVmatGeneral d (labelRank x) (fourStageD d s.raw s.q s.pts) (fourStageZ d s.raw s.q s.pts) r c):=by
   unfold physicalVmatGeneral
   exact mono_local _ _ (fourD_local s.raw s.q s.pts hY hZ _) (fourZ_local s.raw s.q s.pts hX hY hZ _) _ _ _
 have hV (r:Fin 18)(c:Fin 24):Local Early (fun d=>labelV s x T d r c):=by
   unfold labelV actualProjectedGeneral
   exact sparseProject_local _ _ _ hm hb r c
 let M:=fun d=>leftGeneral L (labelV s x T d)
 let F:=fun d=>rightGeneral L (labelV s x T d)
 have hM (r c:Fin 18):Local Early (fun d=>M d r c):=hV r _
 have hF (r:Fin 18)(c:Fin 6):Local Early (fun d=>F d r c):=hV r _
 unfold labelU uLaneGeneral
 apply uDot_local
 · exact hV _
 · intro t
   unfold kCenterGeneral
   exact (center_local 181 (by change 181<207;decide:Early 181) s.q (s.raw 181) (s.raw 182) (s.raw (reading183 (L (L.symm t)))) _ (kernelRaw_local s.raw M F hM hF (L.symm t))).2
#print axioms labelU_local
end
end AtlasD6SourceLabel