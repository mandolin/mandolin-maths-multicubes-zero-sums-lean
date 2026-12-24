import RR1296D4B2ActualStartFoldNorm
import RR1296D4B2ActualResidualDescend
namespace RR1296D4B2ActualStartNormQ
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6LiteralAdjMV AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage RR1296D4B2ActualStartInitialNorm RR1296D4B2ActualStartFoldNorm RR1296D4B2ActualResidualDescend
set_option maxHeartbeats 1500000
lemma actual_start_normQ {K:Type*}[Field K][CharZero K](s:Start ℤ)(d:Fin 364→ℤ)(hd:∀i,(d i:K)≠0)
 (h:FourLowerSession (Int.castRingHom K) d s.raw s.q s.pts)
 (h137:d 137=s.raw 137*s.b+s.raw 138*s.q)(h139:d 139=s.raw 139+s.raw 140*s.q)(h181:d 181=s.raw 181+s.raw 182*s.q)
 (hU:s.bU^3-2*s.b^3=s.q*s.eU)(hI:s.bI^2+s.b^2=s.q*s.eI)
 (hSupp:∀j:Fin 4,d (supportRead j)=s.raw (supportRead j)*(sup s j d).num+s.raw (supportReadNext j)*s.q)
 (u0 i0 w:K)(hu:u0^3=2)(hi:i0^2= -1)(hw:w^3=1)(hw':w≠1):
 residual (Int.castRingHom ℚ) d s.q (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol (Int.castRingHom ℚ) d (aPack s d)) (pol (Int.castRingHom ℚ) d (bPack s d)) (pol (Int.castRingHom ℚ) d (cPack s d))) (S4 s d):=by
 have R0:=actual_start_initial_norm (Int.castRingHom K) s d hd h137 h139 hU hI u0 i0 w hu hi hw hw'
 have R4:=actual_start_fold_norm (Int.castRingHom K) s d hd h h181 hSupp R0
 exact residual_descend d s.q _ _ _ _ R4
#print axioms actual_start_normQ
end RR1296D4B2ActualStartNormQ
