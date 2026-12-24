import D6SourceZeroTagBank
import D6SourceZeroTagAALocal
import D6SourceZeroTagSupportLocal
import D6SourceGeneralLabelGLocal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortOpsMap
open D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
lemma zeroG0_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 28):
 Local Early (fun d=>zeroNorm d (zeroAA s d) k):=by
 have ha:TapeLocal Early (fun d=>zeroA (zeroAA s d)):=fun j=>zeroAA_local s hX hY hZ _
 have hb:TapeLocal Early (fun d=>zeroB (zeroAA s d)):=fun j=>zeroAA_local s hX hY hZ _
 have hc:TapeLocal Early (fun d=>zeroC (zeroAA s d)):=fun j=>zeroAA_local s hX hY hZ _
 unfold zeroNorm
 exact tapeAdd_local (tapeAdd_local (tapeCube_local ha) (tapeMk_local (tapeP_local Early) (tapeAdd_local (tapeCube_local hb) (tapeMk_local (tapeP_local Early) (tapeCube_local hc))))) (tapeNeg_local (tapeSc_local (const_local Early 3) (tapeMk_local (tapeP_local Early) (tapeMk_local (tapeMk_local ha hb) hc)))) k
lemma zeroG1_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 25):
 Local Early (fun d=>zeroG1 s d k):=quot_local (n:=3) _ _ (padded_local _ (labelDX_local s hY hZ 0)) (zeroG0_local s hX hY hZ) k
lemma zeroG2_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 22):
 Local Early (fun d=>zeroG2 s d k):=quot_local (n:=3) _ _ (padded_local _ (labelDX_local s hY hZ 1)) (zeroG1_local s hX hY hZ) k
lemma zeroG3_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 16):
 Local Early (fun d=>zeroG3 s d k):=quot_local (n:=6) _ _ (padded_local _ (labelDX_local s hY hZ 2)) (zeroG2_local s hX hY hZ) k
theorem zeroG4_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 10):
 Local Early (fun d=>zeroG4 s d k):=quot_local (n:=6) _ _ (padded_local _ (labelDX_local s hY hZ 3)) (zeroG3_local s hX hY hZ) k
theorem zeroLead_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j)):
 Local Early (fun d=>lead215 (zeroG4 s d)):=mul_local (const_local Early 6) (zeroG4_local s hX hY hZ 9)
#print axioms zeroLead_local
end
end AtlasD6SourceLabel
