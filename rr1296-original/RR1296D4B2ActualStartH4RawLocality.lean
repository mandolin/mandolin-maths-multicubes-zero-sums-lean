import RR1296D4B2ActualSupportProductEval
import RR1296D4B2ActualSupportSameRaw
namespace RR1296D4B2ActualStartH4RawLocality
open D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalH0Exact D6Tag1PhysicalOrchestration AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualEarlyRawLocality RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualStartSupportAlign
set_option maxHeartbeats 1200000
lemma H4_eq (s:Start ℤ)(d:Fin 364→ℤ):(S4 s d).H=removeH d (h3 s d) (dX s d 3):=by unfold S4;rw [AtlasD6ActualFourFold.step_H,S3H];rfl
lemma H4_agree175 (s:Start ℤ)(w d:Fin 364→ℤ)(h:∀k,k.val<175→w k=s.raw k):
 (S4 {s with raw:=w} d).H=(S4 s d).H:=by
 have HD:dX {s with raw:=w} d=dX s d:=by unfold dX;exact (fourStageDZV_agree175 d s.raw w s.q s.pts h).1
 have HU:=(startup_ui_agree175 d s.raw w s.q s.b s.bU s.bI h).1
 have H0:h0 {s with raw:=w} d=h0 s d:=by unfold h0;rw [HU]
 have H1:h1 {s with raw:=w} d=h1 s d:=by unfold h1;rw [H0,HD]
 have H2:h2 {s with raw:=w} d=h2 s d:=by unfold h2;rw [H1,HD]
 have H3:h3 {s with raw:=w} d=h3 s d:=by unfold h3;rw [H2,HD]
 rw [H4_eq,H4_eq,H3,HD]
#print axioms H4_agree175
end RR1296D4B2ActualStartH4RawLocality
