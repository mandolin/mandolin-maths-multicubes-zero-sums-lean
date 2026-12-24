import D6SourceZeroTagGLocal
import D6SourceGeneralLabelProjectionLocal
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortOpsMap
open D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
lemma zeroD0_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin 10):
 Local Before228 (fun d=>D0Tape d s.raw s.q (zeroG4 s d) k):=by
 have hv:Local Before228 (fun d=>(lowerLeadInv d s.raw (lead215 (zeroG4 s d))).1):=
   (inverse_local 215 (Or.inr (Or.inl rfl):Before228 215) (s.raw 215) (s.raw 216) _ (widen (zeroLead_local s hX hY hZ))).1
 have ha:=mul_local (const_local Before228 6) hv
 unfold D0Tape monic9Tape
 split
 · exact (center_local 217 (Or.inr (Or.inr rfl):Before228 217) s.q (s.raw 217) (s.raw 218) _
      _ (mul_local (widen (zeroG4_local s hX hY hZ _)) ha)).1
 · exact const_local Before228 1
lemma zeroR_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))(k:Fin (15)):
 Local Before228 (fun d=>projectionRGeneral d 6 (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d)) k):=by
 have ha:∀j,Local Early (fun d=>zeroA (zeroAA s d) j):=fun j=>zeroAA_local s hX hY hZ _
 have hb:∀j,Local Early (fun d=>zeroB (zeroAA s d) j):=fun j=>zeroAA_local s hX hY hZ _
 have hc:∀j,Local Early (fun d=>zeroC (zeroAA s d) j):=fun j=>zeroAA_local s hX hY hZ _
 exact widen (add_local (mulTape_local _ _ hb hb k.val) (neg_local (mulTape_local _ _ ha hc k.val)))
theorem zeroProj_local (s:Start ℚ)(hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j)):
 Local Before228 (zeroProj s):=support_det_local 8 _ _ (padded_local _ (zeroD0_local s hX hY hZ)) (zeroR_local s hX hY hZ)
#print axioms zeroProj_local
end
end AtlasD6SourceLabel
