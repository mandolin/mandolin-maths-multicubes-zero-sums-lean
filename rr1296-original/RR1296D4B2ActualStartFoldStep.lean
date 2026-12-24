import RR1296D4B2ActualStartInitialNorm
namespace RR1296D4B2ActualStartFoldStep
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6LiteralAdjMV AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage D6ActualVmat
set_option maxHeartbeats 1200000
lemma actual_start_fold_step {K:Type*}[Field K][CharZero K](φ:ℤ→+*K)(s:Start ℤ)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)
 (hsession:FourLowerSession φ d s.raw s.q s.pts)(h181:d 181=s.raw 181+s.raw 182*s.q)
 (j:Fin 4){h l m:Nat}(st:Stage ℤ h l m)
 (hr:d (supportRead j)=s.raw (supportRead j)*(actualSupportD d (width j-1) (padded (List.ofFn (packed s d j).D)) (List.ofFn st.H)).1.num+s.raw (supportReadNext j)*s.q)
 (h0:residual φ d s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d (aPack s d)) (pol φ d (bPack s d)) (pol φ d (cPack s d))) st):
 residual φ d s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d (aPack s d)) (pol φ d (bPack s d)) (pol φ d (cPack s d))) (physicalFibreStep d s.raw j st (aPack s d) (bPack s d) (cPack s d) (packed s d j)):=by
 have F:FibreInputSpecs φ d s.raw s.q j (aPack s d) (bPack s d) (cPack s d) st.H (packed s d j):=
  realPackedFibre_inputSpecs φ d s.raw hd s.q s.pts (u s d) (ii s d) hsession h181 j st.H hr
 exact useFibre_preserves φ d hd s.q _ st _ h0 (fibreInputSpecs_legal φ d s.raw hd s.q j st _ _ _ _ F)
#print axioms actual_start_fold_step
end RR1296D4B2ActualStartFoldStep
