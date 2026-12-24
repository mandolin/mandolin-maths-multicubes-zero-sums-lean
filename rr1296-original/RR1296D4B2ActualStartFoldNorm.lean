import RR1296D4B2ActualStartFoldStep
import RR1296D4B2ActualStartSupportAlign
namespace RR1296D4B2ActualStartFoldNorm
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6LiteralAdjMV AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualStartFoldStep RR1296D4B2ActualStartSupportAlign
set_option maxHeartbeats 1500000
lemma actual_start_fold_norm {K:Type*}[Field K][CharZero K](φ:ℤ→+*K)(s:Start ℤ)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)
 (h:FourLowerSession φ d s.raw s.q s.pts)(h181:d 181=s.raw 181+s.raw 182*s.q)
 (hSupp:∀j:Fin 4,d (supportRead j)=s.raw (supportRead j)*(sup s j d).num+s.raw (supportReadNext j)*s.q)
 (h0:residual φ d s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d (aPack s d)) (pol φ d (bPack s d)) (pol φ d (cPack s d))) (S0 s d)):
 residual φ d s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d (aPack s d)) (pol φ d (bPack s d)) (pol φ d (cPack s d))) (S4 s d):=by
 have r0:=hSupp 0
 have r1:=hSupp 1
 have r2:=hSupp 2
 have r3:=hSupp 3
 rw [sup0] at r0
 rw [sup1] at r1
 rw [sup2] at r2
 rw [sup3] at r3
 have F0:=actual_start_fold_step φ s d hd h h181 0 (S0 s d) r0 h0
 have F1:=actual_start_fold_step φ s d hd h h181 1 (S1 s d) r1 F0
 have F2:=actual_start_fold_step φ s d hd h h181 2 (S2 s d) r2 F1
 exact actual_start_fold_step φ s d hd h h181 3 (S3 s d) r3 F2
#print axioms actual_start_fold_norm
end RR1296D4B2ActualStartFoldNorm
