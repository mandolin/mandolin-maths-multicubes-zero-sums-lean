import D6SourceZeroTagVFold
import D6SourceGeneralLabelAALocal
import D6SourceGeneralStartupLocal
import D6LabelLocal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6InitialHLocality AtlasD6SourceCell AtlasD6PortLocality AtlasD6BasisLocality AtlasD6ProjectedLocality AtlasD6SupportLocality AtlasD6PrimitiveLocality AtlasD6AdjLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6FourCoeffLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6FormalActualPorts D6LiteralAdjMV D6Tag1CenteredPhysical D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1PhysicalVmat D6ActualProjectedTagOne D6ActualVmat Matrix GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
theorem zeroAA_local (s:Start ℚ)
 (hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 24):
 Local Early (fun d=>zeroAA s d k):=by
 have hm (r:Fin 18)(c:Fin 24):
   Local Early (fun d=>physicalVmatGeneral d 6 (fourStageD d s.raw s.q s.pts) (fourStageZ d s.raw s.q s.pts) r c):=by
   unfold physicalVmatGeneral
   exact mono_local _ _ (fourD_local s.raw s.q s.pts hY hZ _) (fourZ_local s.raw s.q s.pts hX hY hZ _) _ _ _
 have hV (r:Fin 18)(c:Fin 24):Local Early (fun d=>zeroV s d r c):=hm r c
 let M:=fun d=>leftGeneral zeroLayout (zeroV s d)
 let F:=fun d=>rightGeneral zeroLayout (zeroV s d)
 have hM (r c:Fin 18):Local Early (fun d=>M d r c):=hV r _
 have hF (r:Fin 18)(c:Fin 6):Local Early (fun d=>F d r c):=hV r _
 unfold zeroAA aaGeneral viaGeneral kCenterGeneral
 exact (center_local 181 (by change 181<207;decide:Early 181) s.q (s.raw 181) (s.raw 182) (s.raw (reading183 (zeroLayout (zeroLayout.symm k)))) _ (kernelRaw_local s.raw M F hM hF (zeroLayout.symm k))).1
#print axioms zeroAA_local
end
end AtlasD6SourceLabel
