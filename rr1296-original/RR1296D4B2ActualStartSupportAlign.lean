import RR1296D4B2ActualStartInitialNorm
import D6CleanActualFourFold
namespace RR1296D4B2ActualStartSupportAlign
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6LiteralAdjMV AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage D6ActualVmat
set_option maxHeartbeats 1200000
lemma S0H (s:Start ℤ)(d:Fin 364→ℤ):(S0 s d).H=h0 s d:=rfl
lemma S1H (s:Start ℤ)(d:Fin 364→ℤ):(S1 s d).H=h1 s d:=by
 unfold S1
 rw [AtlasD6ActualFourFold.step_H,S0H]
 rfl
lemma S2H (s:Start ℤ)(d:Fin 364→ℤ):(S2 s d).H=h2 s d:=by
 unfold S2
 rw [AtlasD6ActualFourFold.step_H,S1H]
 rfl
lemma S3H (s:Start ℤ)(d:Fin 364→ℤ):(S3 s d).H=h3 s d:=by
 unfold S3
 rw [AtlasD6ActualFourFold.step_H,S2H]
 rfl
lemma sup0 (s:Start ℤ)(d:Fin 364→ℤ):sup s 0 d=(actualSupportD d 2 (padded (List.ofFn (packed s d 0).D)) (List.ofFn (S0 s d).H)).1:=by
 rw [S0H];rfl
lemma sup1 (s:Start ℤ)(d:Fin 364→ℤ):sup s 1 d=(actualSupportD d 2 (padded (List.ofFn (packed s d 1).D)) (List.ofFn (S1 s d).H)).1:=by
 rw [S1H];rfl
lemma sup2 (s:Start ℤ)(d:Fin 364→ℤ):sup s 2 d=(actualSupportD d 5 (padded (List.ofFn (packed s d 2).D)) (List.ofFn (S2 s d).H)).1:=by
 rw [S2H];rfl
lemma sup3 (s:Start ℤ)(d:Fin 364→ℤ):sup s 3 d=(actualSupportD d 5 (padded (List.ofFn (packed s d 3).D)) (List.ofFn (S3 s d).H)).1:=by
 rw [S3H];rfl
#print axioms sup0
#print axioms sup1
#print axioms sup2
#print axioms sup3
end RR1296D4B2ActualStartSupportAlign
