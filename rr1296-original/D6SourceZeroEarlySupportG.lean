import D6SourceZeroTagBank
import D6SourceZeroEarlyAALocal
import D6SourceZeroTagSupportLocal
import D6SourceGeneralLabelSupportLocal
import D6SourceGeneralLabelBank
import D6CleanActualRoot228
set_option linter.all false
namespace AtlasD6ZeroEarly
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6ActualLiftLocality AtlasD6InitialHLocality AtlasD6ActualG4Locality AtlasD6ActualRoot228 AtlasD6PrimitiveLocality AtlasD6UniversalStart AtlasD6UniversalBank
open D6PhysicalQuotient D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualUpperPorts D6ActualVmat GammaActualAllFixedNat
noncomputable section
local notation "PT" => Port (Fin 364) ℚ
lemma zeroDX_local (s:Start ℚ)(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(j:Fin 4)(k:Fin (width j+1)):Local ZeroEarly (fun d=>dX s d j k):=fourD_local s.raw s.q s.pts hY hZ j k
lemma zeroH0_local (s:Start ℚ)(k:Fin 1):
 Local ZeroEarly (fun d=>zeroH0 s d k):=by
 change Local ZeroEarly (fun _=>pConst (1:ℚ))
 exact const_local ZeroEarly 1
lemma zeroH1_local (s:Start ℚ)(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:_):
 Local ZeroEarly (fun d=>zeroH1 s d k):=removeH_local (n:=3) _ _ (zeroH0_local s) (zeroDX_local s hY hZ 0) k
lemma zeroH2_local (s:Start ℚ)(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:_):
 Local ZeroEarly (fun d=>zeroH2 s d k):=removeH_local (n:=3) _ _ (zeroH1_local s hY hZ) (zeroDX_local s hY hZ 1) k
lemma zeroH3_local (s:Start ℚ)(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:_):
 Local ZeroEarly (fun d=>zeroH3 s d k):=removeH_local (n:=6) _ _ (zeroH2_local s hY hZ) (zeroDX_local s hY hZ 2) k
theorem zeroSup_local (s:Start ℚ)(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(j:Fin 4):
 Local ZeroEarly (zeroSup s j):=by
 fin_cases j
 · exact support_det_local 2 _ _ (padded_local _ (zeroDX_local s hY hZ 0)) (zeroH0_local s)
 · exact support_det_local 2 _ _ (padded_local _ (zeroDX_local s hY hZ 1)) (zeroH1_local s hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (zeroDX_local s hY hZ 2)) (zeroH2_local s hY hZ)
 · exact support_det_local 5 _ _ (padded_local _ (zeroDX_local s hY hZ 3)) (zeroH3_local s hY hZ)



lemma quot_local {n l:Nat}(D:(Fin 364→ℚ)→Nat→PT)(G:(Fin 364→ℚ)→Fin l→PT)
 (hD:∀k,Local ZeroEarly (fun d=>D d k))(hG:∀k,Local ZeroEarly (fun d=>G d k))(k:Fin (l-n)):
 Local ZeroEarly (fun d=>quotTape d (n:=n) (D d) (G d) k) :=
 AtlasD6SupportLocality.dv_local n (l-n) D _ hD (padded_local G hG) (n+k.val)
lemma zeroG0_local (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:Fin 28):
 Local ZeroEarly (fun d=>zeroNorm d (zeroAA s d) k):=by
 have ha:TapeLocal ZeroEarly (fun d=>zeroA (zeroAA s d)):=fun j=>zeroAA_local s hX hY hZ _
 have hb:TapeLocal ZeroEarly (fun d=>zeroB (zeroAA s d)):=fun j=>zeroAA_local s hX hY hZ _
 have hc:TapeLocal ZeroEarly (fun d=>zeroC (zeroAA s d)):=fun j=>zeroAA_local s hX hY hZ _
 unfold zeroNorm
 exact tapeAdd_local (tapeAdd_local (tapeCube_local ha) (tapeMk_local (tapeP_local ZeroEarly) (tapeAdd_local (tapeCube_local hb) (tapeMk_local (tapeP_local ZeroEarly) (tapeCube_local hc))))) (tapeNeg_local (tapeSc_local (const_local ZeroEarly 3) (tapeMk_local (tapeP_local ZeroEarly) (tapeMk_local (tapeMk_local ha hb) hc)))) k
lemma zeroG1_local (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:Fin 25):
 Local ZeroEarly (fun d=>zeroG1 s d k):=quot_local (n:=3) _ _ (padded_local _ (zeroDX_local s hY hZ 0)) (zeroG0_local s hX hY hZ) k
lemma zeroG2_local (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:Fin 22):
 Local ZeroEarly (fun d=>zeroG2 s d k):=quot_local (n:=3) _ _ (padded_local _ (zeroDX_local s hY hZ 1)) (zeroG1_local s hX hY hZ) k
lemma zeroG3_local (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:Fin 16):
 Local ZeroEarly (fun d=>zeroG3 s d k):=quot_local (n:=6) _ _ (padded_local _ (zeroDX_local s hY hZ 2)) (zeroG2_local s hX hY hZ) k
theorem zeroG4_local (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j))(k:Fin 10):
 Local ZeroEarly (fun d=>zeroG4 s d k):=quot_local (n:=6) _ _ (padded_local _ (zeroDX_local s hY hZ 3)) (zeroG3_local s hX hY hZ) k
theorem zeroLead_local (s:Start ℚ)(hX:∀j,DenSupport ZeroEarly (s.pts.x j))(hY:∀j,DenSupport ZeroEarly (s.pts.y j))(hZ:∀j,DenSupport ZeroEarly (s.pts.z j)):
 Local ZeroEarly (fun d=>lead215 (zeroG4 s d)):=mul_local (const_local ZeroEarly 6) (zeroG4_local s hX hY hZ 9)
#print axioms zeroLead_local
end
end AtlasD6ZeroEarly

